import EpicFail.Clean
import EpicFail.Blocking

noncomputable section
namespace EpicFail.Three

/-- The budget dominates each of the three terms separately. -/
def Budget (n f b : ℕ) := n^4 ≤ b^3 ∧ n^6 * f^3 ≤ b^5 ∧ n*f ≤ b

theorem numerical {n f b j d t : ℕ} (budget : Budget n f b)
    (hj : 0 < j) (hd : j ≤ 12*n*d) (hl : j*d*d ≤ 2*t)
    (hu : t^2 ≤ n^2 * (t + j*(2*f)*(2*f+1)^2 + j*(2*f)*(2*f+1)^2)) :
    j ≤ 24*b := by
  obtain ⟨h1,h2,_⟩ := budget
  have cube : j^3 ≤ 288*n^2*t := by
    calc
      j^3 = j * j^2 := by ring
      _ ≤ j * (12*n*d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
      _ = 144*n^2*(j*d*d) := by ring
      _ ≤ 144*n^2*(2*t) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  rcases le_or_gt t (2*n^2) with ht|ht
  · apply le_of_not_gt
    intro bad
    have strict := Nat.pow_lt_pow_left bad (show 3 ≠ 0 by decide)
    apply strict.not_ge
    calc
      j^3 ≤ 288*n^2*(2*n^2) := cube.trans (Nat.mul_le_mul_left _ ht)
      _ = 576*n^4 := by ring
      _ ≤ 24^3*b^3 := Nat.mul_le_mul (by decide) h1
      _ = _ := by ring
  · have row : 2*f * (2*f+1)^2 ≤ 18 * f^3 := by
      by_cases hf : f = 0
      · simp [hf]
      calc
        _ ≤ 2*f * (3*f)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by ring
    have tsq : t^2 ≤ 72*n^2*j*f^3 := by
      have lt := Nat.mul_le_mul_right t ht.le
      have small : t^2 ≤ 4*n^2*j*(2*f*(2*f+1)^2) := by
        linarith only [lt, hu]
      exact small.trans ((Nat.mul_le_mul_left (4*n^2*j) row).trans (by apply le_of_eq; ring))
    have le : j^5 ≤ (24*b)^5 := by
      apply Nat.le_of_mul_le_mul_left _ hj
      calc
        j*j^5 = (j^3)^2 := by ring
        _ ≤ (288*n^2*t)^2 := Nat.pow_le_pow_left cube _
        _ = 288^2*n^4*t^2 := by ring
        _ ≤ 288^2*n^4*(72*n^2*j*f^3) := Nat.mul_le_mul_left _ tsq
        _ = j*((288^2*72)*(n^6*f^3)) := by ring
        _ ≤ j*(24^5*b^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide) h2)
        _ = _ := by ring
    exact le_of_not_gt fun bad => (Nat.pow_lt_pow_left bad (by decide : 5 ≠ 0)).not_ge le

variable {V : Type*} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {f b : ℕ}

theorem clean_bound (h : Clean H r B (2*f)) (budget : Budget (Fintype.card V) f b) :
    H.card ≤ 24*b := by
  by_contra! bad
  let n := Fintype.card V
  have hj : 0 < H.card := by omega
  obtain ⟨e,_⟩ := Finset.card_pos.mp hj
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨(ends e).1⟩
  have hnb : n ≤ b := by
    have le : n^3 ≤ b^3 := (Nat.pow_le_pow_right hn (by decide : 3 ≤ 4)).trans budget.1
    exact le_of_not_gt fun hb => (Nat.pow_lt_pow_left hb (by decide : 3 ≠ 0)).not_ge le
  let d := H.card / (6*n)
  have pos : 0 < 6*n := by omega
  have hsmall : n * (6*d) ≤ H.card := by
    rw [show n*(6*d) = (6*n)*d by ring]
    exact Nat.mul_div_le _ _
  have hd : 2*(2*f) ≤ d := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have hnf : n*f ≤ b := budget.2.2
    rw [show 2*(2*f)*(6*n) = 24*(n*f) by ring]
    omega
  have hd1 : 1 ≤ d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have hlarge : H.card ≤ 12*n*d := by
    have lt : H.card < 6*n*(d+1) := Nat.lt_mul_div_succ _ pos
    exact lt.le.trans ((Nat.mul_le_mul_left (6*n) (show d+1 ≤ 2*d by omega)).trans
      (by apply le_of_eq; ring))
  exact bad.not_ge (numerical budget hj hlarge (path_count h hd hsmall) (dispersion h))

/-- Theorem 4.1. This uses only a global cardinality bound on blocks. -/
theorem theorem_four_one (hs : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (hd : Double H r 3 B) (hb : B.card ≤ f * H.card) (budget : Budget (Fintype.card V) f b) :
    H.card ≤ 48*b := by
  obtain ⟨J,_,le,hj⟩ := prune hs hi hd hb
  have bound := clean_bound hj budget
  omega

/-- Theorem 1.2. No structural hypothesis on the unknown emulator. -/
theorem theorem_one_two (E : Edges V) (w : Weight V) (hs : ∀ x, s(x,x) ∉ E)
    (budget : Budget (Fintype.card V) f b) :
    ∃ H ⊆ E, EFT E H w f 5 ∧ H.card ≤ 48*b := by
  obtain ⟨H,sub,eft,r,B,ho,hd,hb⟩ := greedy_certificate E w f 3 (by decide)
  exact ⟨H,sub,eft,theorem_four_one (fun x hx => hs x (sub hx)) ho.1 hd hb budget⟩

theorem budget_of_free {n C : ℕ} (hc : 1 ≤ C) (hf : f^9 ≤ C^9 * n^2)
    (hb : n^4 ≤ b^3) : Budget n f (C*b) := by
  refine ⟨hb.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hc) _),?_,?_⟩
  · have le : (n^6*f^3)^3 ≤ ((C*b)^5)^3 := by
      calc
        _ = n^18*f^9 := by ring
        _ ≤ n^18*(C^9*n^2) := Nat.mul_le_mul_left _ hf
        _ = C^9*(n^4)^5 := by ring
        _ ≤ C^15*(b^3)^5 := Nat.mul_le_mul (Nat.pow_le_pow_right hc (by decide))
          (Nat.pow_le_pow_left hb _)
        _ = _ := by ring
    exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).not_ge le
  · by_cases hn : n = 0
    · simp [hn]
    have le : (n*f)^9 ≤ (C*b)^9 := by
      calc
        _ = n^9*f^9 := by ring
        _ ≤ n^9*(C^9*n^2) := Nat.mul_le_mul_left _ hf
        _ = C^9*n^11 := by ring
        _ ≤ C^9*n^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
        _ = C^9*(n^4)^3 := by ring
        _ ≤ C^9*(b^3)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
        _ = _ := by ring
    exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by decide : 9 ≠ 0)).not_ge le

theorem rounded_cube (n : ℕ) : ∃ b : ℕ, n^4 ≤ b^3 ∧ b^3 ≤ 8*n^4 := by
  by_cases hn : n = 0
  · exact ⟨0,by simp [hn]⟩
  have ex : ∃ b : ℕ, n^4 ≤ b^3 := ⟨n^4,Nat.le_self_pow (by decide) _⟩
  let b := Nat.find ex
  have hb : n^4 ≤ b^3 := Nat.find_spec ex
  refine ⟨b,hb,?_⟩
  have hpos : 1 ≤ n^4 := Nat.le_trans (by omega : 1 ≤ n) (Nat.le_self_pow (by decide) _)
  by_cases h : b ≤ 1
  · have := Nat.pow_le_pow_left h 3
    omega
  have low : (b-1)^3 < n^4 := lt_of_not_ge (Nat.find_min ex
    (show b-1 < b by omega))
  calc
    b^3 ≤ (2*(b-1))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*(b-1)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low.le

/-- Corollary 1.3, including any fixed constant in the fault range. -/
theorem corollary_one_three (E : Edges V) (w : Weight V) (hs : ∀ x, s(x,x) ∉ E)
    {C : ℕ} (hc : 1 ≤ C) (hf : f^9 ≤ C^9 * (Fintype.card V)^2) :
    ∃ H ⊆ E, EFT E H w f 5 ∧ H.card^3 ≤ (96*C)^3 * (Fintype.card V)^4 := by
  obtain ⟨b,hb,hu⟩ := rounded_cube (Fintype.card V)
  obtain ⟨H,sub,eft,h⟩ := theorem_one_two E w hs (budget_of_free hc hf hb)
  refine ⟨H,sub,eft,(Nat.pow_le_pow_left h 3).trans ?_⟩
  calc
    (48*(C*b))^3 = (48*C)^3*b^3 := by ring
    _ ≤ (48*C)^3*(8*(Fintype.card V)^4) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

/-- A root-free, unconditional finite statement. The disjunction expresses a
constant times the largest of the three terms in the paper. -/
theorem five_emulator (E : Edges V) (w : Weight V) (hs : ∀ x, s(x,x) ∉ E) (f : ℕ) :
    let n := Fintype.card V
    ∃ H ⊆ E, EFT E H w f 5 ∧ (H.card^3 ≤ 96^3 * n^4 ∨
      H.card^5 ≤ 96^5 * (n^6*f^3) ∨ H.card ≤ 96*n*f) := by
  classical
  let n := Fintype.card V
  have ex : ∃ b, Budget n f b := by
    let b := n^4 + n^6*f^3 + n*f
    refine ⟨b,?_,?_,?_⟩
    · exact le_trans (show n^4 ≤ b by unfold b; omega) (Nat.le_self_pow (by decide) _)
    · exact le_trans (show n^6*f^3 ≤ b by unfold b; omega) (Nat.le_self_pow (by decide) _)
    · unfold b; omega
  let b := Nat.find ex
  obtain ⟨H,sub,eft,hb⟩ := theorem_one_two E w hs (Nat.find_spec ex)
  change H.card ≤ 48*b at hb
  refine ⟨H,sub,eft,?_⟩
  by_cases small : b ≤ 1
  · left
    by_cases hn : n = 0
    · have hz : b ≤ 0 := Nat.find_min' ex (by simp [Budget,hn])
      have : H.card = 0 := by omega
      simp [this]
    · have hn' : 1 ≤ n^4 := Nat.le_trans (by omega : 1 ≤ n) (Nat.le_self_pow (by decide) _)
      exact (Nat.pow_le_pow_left (show H.card ≤ 96 by omega) _).trans
        (Nat.le_mul_of_pos_right _ hn')
  have fail : ¬ Budget n f (b-1) := Nat.find_min ex (show b-1 < b by omega)
  have le : H.card ≤ 96*(b-1) := by omega
  unfold Budget at fail
  by_cases h1 : n^4 ≤ (b-1)^3
  · by_cases h2 : n^6*f^3 ≤ (b-1)^5
    · right; right
      have h3 : b-1 < n*f := lt_of_not_ge fun h => fail ⟨h1,h2,h⟩
      rw [mul_assoc]
      exact le.trans (Nat.mul_le_mul_left _ h3.le)
    · right; left
      refine (Nat.pow_le_pow_left le 5).trans ?_
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (le_of_not_ge h2)
  · left
    refine (Nat.pow_le_pow_left le 3).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (le_of_not_ge h1)

end EpicFail.Three
