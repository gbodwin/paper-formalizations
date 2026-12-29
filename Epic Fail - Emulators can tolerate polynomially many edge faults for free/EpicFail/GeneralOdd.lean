import EpicFail.GeneralMeets
import EpicFail.Two

namespace EpicFail.Odd
variable {V : Type} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {f h k n b : ℕ}

def constant (h : ℕ) := factor h (meetFactor h)

theorem constant_pos (h : ℕ) : 1 ≤ constant h := by unfold constant factor; omega

theorem theorem_four_two (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (hb : B.card ≤ f*H.card)
    (budget : Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    H.card ≤ constant h * b := by
  have base := budget.1
  by_cases hz : h = 0
  · subst h
    simp only [Nat.mul_zero,zero_add,pow_one] at base
    exact (Two.simple_size H).trans (base.trans (Nat.le_mul_of_pos_left _ (constant_pos _)))
  by_cases hn : Fintype.card V = 0
  · exact (Two.simple_size H).trans (by simp [hn])
  have hh : 1 ≤ h := by omega
  by_cases hf : 1 ≤ f
  · exact conditional_four_two simple hi hd hb hf hh (factor_pos h) (general_dispersion hh) budget
  have small : Budget (Fintype.card V) 1 (2*h+1) (h+1) b := by
    simpa using free (k := 2*h+1) (m := h+1) (C := 1) (f := 1) (by omega)
      (by omega) le_rfl (by simp; omega) base
  exact conditional_four_two simple hi hd (hb.trans (Nat.mul_le_mul_right _ (by omega : f ≤ 1)))
    le_rfl hh (factor_pos h) (general_dispersion hh) small

theorem theorem_one_four (E : Edges V) (w : Weight V) (simple : ∀ x, s(x,x) ∉ E)
    (budget : Budget (Fintype.card V) f (2*h+1) (h+1) b) :
    ∃ H ⊆ E, EFT E H w f (2*(2*h+1)-1) ∧ H.card ≤ constant h * b := by
  obtain ⟨H,sub,eft,r,B,ho,hd,hb⟩ := greedy_certificate E w f (2*h+1) (by omega)
  exact ⟨H,sub,eft,theorem_four_two (fun x hx => simple x (sub hx)) ho.1 hd hb budget⟩

theorem rounded_power (n k : ℕ) (pos : 0 < k) :
    ∃ b : ℕ, n ≤ b^k ∧ b^k ≤ 2^k*n := by
  classical
  have ex : ∃ b : ℕ, n ≤ b^k := ⟨n,Nat.le_self_pow pos.ne' _⟩
  let b := Nat.find ex
  refine ⟨b,Nat.find_spec ex,?_⟩
  by_cases hz : b = 0
  · simp [hz,zero_pow pos.ne']
  have low : (b-1)^k < n := lt_of_not_ge (Nat.find_min ex (show b-1 < b by omega))
  by_cases one : b = 1
  · rw [one,one_pow]; exact Nat.mul_pos (by positivity) (by omega)
  exact (Nat.pow_le_pow_left (show b ≤ 2*(b-1) by omega) _).trans
    (by rw [mul_pow]; exact Nat.mul_le_mul_left _ low.le)

theorem corollary_one_five (E : Edges V) (w : Weight V) (simple : ∀ x, s(x,x) ∉ E)
    {K : ℕ} (hk : 1 ≤ K)
    (small : f^((2*h+1)*(h+1)) ≤ K^((2*h+1)*(h+1)) * Fintype.card V) :
    ∃ H ⊆ E, EFT E H w f (2*(2*h+1)-1) ∧
      H.card^(2*h+1) ≤ (2*constant h*K)^(2*h+1) * (Fintype.card V)^(2*h+2) := by
  obtain ⟨b,base,up⟩ := rounded_power ((Fintype.card V)^(2*h+2)) (2*h+1) (by omega)
  obtain ⟨H,sub,eft,le⟩ := theorem_one_four E w simple
    (free (by omega) (by omega) hk small base)
  refine ⟨H,sub,eft,(Nat.pow_le_pow_left le _).trans ?_⟩
  rw [← mul_assoc,mul_pow,mul_assoc 2 (constant h) K,mul_pow 2]
  exact (Nat.mul_le_mul_left _ up).trans (by apply le_of_eq; ring)

/-- A finite version of the four-term estimate without any size hypothesis. -/
def Size (n f k m C j : ℕ) :=
  j^k ≤ C^k*n^(k+1) ∨ j^(k+2) ≤ C^(k+2)*(n^(k+3)*f^k) ∨
  j^(k+1) ≤ C^(k+1)*(n^(k+2)*f^m) ∨ j ≤ C*(n*f)

theorem odd_emulator (E : Edges V) (w : Weight V) (simple : ∀ x, s(x,x) ∉ E)
    (f h : ℕ) : ∃ H ⊆ E, EFT E H w f (2*(2*h+1)-1) ∧
      Size (Fintype.card V) f (2*h+1) (h+1) (2*constant h) H.card := by
  classical
  let n := Fintype.card V
  let k := 2*h+1
  have pos : 0 < k := by unfold k; omega
  have ex : ∃ b, Budget n f k (h+1) b := by
    let z := n^(k+1) + n^(k+3)*f^k + n^(k+2)*f^(h+1) + n*f
    refine ⟨z,?_,?_,?_,by unfold z; omega⟩
    all_goals exact le_trans (by unfold z; omega) (Nat.le_self_pow (by omega) z)
  let b := Nat.find ex
  obtain ⟨H,sub,eft,hb⟩ := theorem_one_four E w simple (Nat.find_spec ex)
  change H.card ≤ constant h*b at hb
  refine ⟨H,sub,eft,?_⟩
  change Size n f k (h+1) (2*constant h) H.card
  by_cases low : b ≤ 1
  · left
    by_cases zero : n = 0
    · have hz : H.card ≤ n^2 := Two.simple_size _
      simp [zero] at hz
      simp [hz,zero_pow pos.ne']
    have up : H.card ≤ 2*constant h :=
      hb.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
    exact (Nat.pow_le_pow_left up _).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have fail : ¬ Budget n f k (h+1) (b-1) := Nat.find_min ex (show b-1 < b by omega)
  have le : H.card ≤ 2*constant h*(b-1) := hb.trans (by
    rw [mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  have aux : ∀ i z : ℕ, ¬z ≤ (b-1)^i → H.card^i ≤ (2*constant h)^i*z := by
    intro i z bad
    refine (Nat.pow_le_pow_left le _).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (le_of_not_ge bad)
  unfold Budget at fail
  by_cases h1 : n^(k+1) ≤ (b-1)^k
  · by_cases h2 : n^(k+3)*f^k ≤ (b-1)^(k+2)
    · by_cases h3 : n^(k+2)*f^(h+1) ≤ (b-1)^(k+1)
      · exact .inr (.inr (.inr (le.trans (Nat.mul_le_mul_left _
          (le_of_not_ge fun h4 => fail ⟨h1,h2,h3,h4⟩)))))
      · exact .inr (.inr (.inl (aux _ _ h3)))
    · exact .inr (.inl (aux _ _ h2))
  · exact .inl (aux _ _ h1)

end EpicFail.Odd
