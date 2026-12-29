import FixedStretch.Charge

namespace FixedStretch
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem total_one : total G ∅ 1 = 2*G.edgeFinset.card := by
  have h0 : ∀ x y : V, fiber G Set.univ 0 x y = if x = y then 1 else 0 := by
    intro x y
    by_cases h : x = y
    · subst y; simp [fiber,finsetWalkLength]
    · simp [fiber,finsetWalkLength,h]
  have h := chosen_step G Set.univ 0
  rw [show after (Set.univ : Set (List V)) = Set.univ by ext; simp [after],
    all_walks,Fintype.sum_prod_type] at h
  simp_rw [h0] at h
  simpa [G.sum_degrees_eq_twice_card_edges] using h

theorem total_edges (i D M : ℕ) (hl : ∀ x, D ≤ G.degree x) (hu : ∀ x, G.degree x ≤ M) :
    2*G.edgeFinset.card*D^i ≤ total G ∅ (i+1) ∧
    total G ∅ (i+1) ≤ 2*G.edgeFinset.card*M^i := by
  induction i with
  | zero => simp [total_one]
  | succ i ih =>
    have h1 := chosen_lower G Set.univ (i+1) D hl
    have h2 := chosen_upper G Set.univ (i+1) M hu
    rw [show after (Set.univ : Set (List V)) = Set.univ by ext; simp [after],
      all_walks,all_walks] at h1 h2
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc,mul_comm _ D,mul_comm _ M]
    exact ⟨(Nat.mul_le_mul_left D ih.1).trans h1,h2.trans (Nat.mul_le_mul_left M ih.2)⟩

def factor (t C R : ℕ) : ℕ :=
  2*R^(t+1) + 2*(4^(t+1)*3*C*R^(t+1) + 4*2^(t+1)*(t+1)*C^2*R^(t+1))

theorem charge_arithmetic (t C R D m b a f : ℕ) (hf : 1 ≤ f)
    (hb : b ≤ f*m) (ha : a ≤ b+2*m) :
    2*m*(R*D)^(t+1) +
      2*(4^(t+1)*a*(R*D)^t * ((R*D)*(C*f^t)) +
        b * (4*2^(t+1)*(R*D)^(t+1) * ((t+1)*(C^2*f^t)))) ≤
    factor t C R * m * (f*D)^(t+1) := by
  have ha' : a ≤ 3*(f*m) := by nlinarith
  have hs : 1 ≤ f^(t+1) := Nat.one_le_pow _ _ hf
  calc
    _ ≤ 2*m*(R*D)^(t+1) * f^(t+1) +
      2*(4^(t+1)*(3*(f*m))*(R*D)^t * ((R*D)*(C*f^t)) +
        (f*m) * (4*2^(t+1)*(R*D)^(t+1) * ((t+1)*(C^2*f^t)))) := by
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hs) (Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ ha'))) (Nat.mul_le_mul_right _ hb)))
    _ = _ := by unfold factor; simp only [mul_pow,pow_succ]; ring

/-- Lemma 8 with an explicit constant. A pair of distinct simple paths is
examined in the graph on their edge union. No uniqueness of the last edge
of a walk is needed. The terms for non-simple walks use augmented marks. -/
theorem lemma8 (S : Set (List V)) {B : Finset (V × Sym2 V)} {g : ℕ}
    (hB : IsBlockingSet G g (B : Set (V × Sym2 V)))
    (t C R D f : ℕ) (hf : 1 ≤ f) (hg : 2*(t+2) ≤ g)
    (hb : B.card ≤ f*G.edgeFinset.card)
    (hu : ∀ x, G.degree x ≤ R*D) (hc : Cap G S (t+2) C f) :
    meets G S (t+2) ≤ factor t C R * G.edgeFinset.card * (f*D)^(t+1) := by
  have ht := (total_edges G (t+1) 0 (R*D) (fun _ => Nat.zero_le _) hu).2
  have hs : total G S (t+2) ≤ total G ∅ (t+2) := by
    rw [← partition_walks G S]
    omega
  unfold meets
  apply (sum_le_sum (s := univ) (fun x _ =>
    charge_local G S hB hg x.1 x.2)).trans
  rw [sum_add_distrib,← mul_sum]
  exact (Nat.add_le_add (hs.trans ht)
    (Nat.mul_le_mul_left 2 (charge_count G S B t C f _ hu hc))).trans
      (charge_arithmetic _ _ _ _ _ _ _ _ hf hb (augmented_size G B))

theorem cap_two (S : Set (List V)) (f : ℕ) : Cap G S 2 1 f := by
  intro j hj hj' x
  have he : j = 1 := by omega
  subst j
  simp only [Nat.sub_self,pow_zero,mul_one]
  apply card_le_one.mpr
  intro p hp q hq
  exact Walk.eq_of_length_le_one (mem_finsetWalkLength_iff.mp (mem_filter.mp hp).1).le
    (mem_finsetWalkLength_iff.mp (mem_filter.mp hq).1).le

theorem lemma2 {B : Finset (V × Sym2 V)} {g : ℕ}
    (hB : IsBlockingSet G g (B : Set (V × Sym2 V)))
    (M f : ℕ) (hf : 1 ≤ f) (hg : 4 ≤ g)
    (hb : B.card ≤ f*G.edgeFinset.card) (hu : ∀ x, G.degree x ≤ M) :
    meets G ∅ 2 ≤ 42 * G.edgeFinset.card * (f*M) := by
  simpa [factor] using lemma8 G ∅ hB 0 1 1 M f hf hg hb
    (by simpa using hu) (cap_two G ∅ f)

/-- Fixed constants, independent of the graph and fault budget. -/
def mult (R Q : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => mult R Q t + (factor t (mult R Q t) R + 1)*Q

theorem cap_step (t Q C f : ℕ) (S A : Set (List V))
    (hc : Cap G S (t+2) C f)
    (ha : ∀ x, (routes G (S ∪ A) (t+2) x).card ≤ Q*f^(t+1)) :
    Cap G (S ∪ A) (t+1+2) (C+Q) f := by
  intro j hj hj' x
  by_cases he : j = t+2
  · subst j
    exact (ha x).trans (Nat.mul_le_mul_right _ (by omega))
  have hs : routes G (S ∪ A) j x ⊆ routes G S j x := by
    intro p hp
    obtain ⟨hl,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hl,fun l h => hp l (.inl h)⟩
  exact (card_le_card hs).trans ((hc j hj (by omega) x).trans
    (Nat.mul_le_mul_right _ (by omega)))

theorem no_length (A : Set (List V)) {i j : ℕ} (ha : ∀ l ∈ A, l.length = j+1)
    (hne : i ≠ j) : chosen G A i = 0 := by
  apply sum_eq_zero
  intro x _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hl,hp⟩ := unpack G A hp
  have := ha _ hp
  rw [Walk.length_support,hl] at this
  omega

theorem cap_induction {B : Finset (V × Sym2 V)} {g : ℕ}
    (hB : IsBlockingSet G g (B : Set (V × Sym2 V)))
    (t R D f Q : ℕ) (hf : 1 ≤ f) (hg : 2*(t+2) ≤ g)
    (hb : B.card ≤ f*G.edgeFinset.card)
    (hl : ∀ x, D ≤ G.degree x) (hu : ∀ x, G.degree x ≤ R*D) :
    ∃ S : Set (List V), (∀ l ∈ S, 2 ≤ l.length ∧ l.length ≤ t+2) ∧
      (∀ j, Q*chosen G S j ≤ total G ∅ j) ∧ Cap G S (t+2) (mult R Q t) f := by
  induction t with
  | zero =>
    refine ⟨∅,by simp,?_,cap_two G ∅ f⟩
    intro j
    simp [chosen]
  | succ t ih =>
    obtain ⟨S,hS,hq,hc⟩ := ih (by omega)
    let C := factor t (mult R Q t) R + 1
    have hm : meets G S (t+2) ≤ C*G.edgeFinset.card*(f*D)^(t+1) :=
      (lemma8 G S hB t _ R D f hf (by omega) hb hu hc).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have ht := (total_edges G (t+1) D (R*D) hl hu).1
    obtain ⟨A,ha,ha',hcap⟩ := lemma9 G S (t+2) f D C Q hf (by unfold C; omega)
      hm ((Nat.mul_le_mul_right _ (show G.edgeFinset.card ≤ 2*G.edgeFinset.card by omega)).trans ht)
    refine ⟨S ∪ A,?_,?_,?_⟩
    · intro l h
      rcases h with h|h
      · have := hS l h; omega
      · have := ha l h; omega
    · intro j
      apply (Nat.mul_le_mul_left Q (chosen_union G S A j)).trans
      by_cases he : j = t+2
      · subst j
        have hz : chosen G S (t+2) = 0 := by
          apply sum_eq_zero
          intro x _
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hl,hp⟩ := unpack G S hp
          have hi := (hS _ hp).2
          rw [Walk.length_support,hl] at hi
          omega
        simpa [hz] using ha'
      · rw [no_length G A ha he,add_zero]
        exact hq j
    · apply cap_step G t (C*Q) _ _ S A hc
      intro x
      apply (hcap x).trans
      exact le_of_eq (by rw [show t+2-1 = t+1 by omega]; ring)

/-- Lemma 10. The blockade set has maximum walk length k-1. -/
theorem lemma10 {B : Finset (V × Sym2 V)} {g : ℕ}
    (hB : IsBlockingSet G g (B : Set (V × Sym2 V)))
    (k R D f Q : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (hg : 2*k ≤ g)
    (hb : B.card ≤ f*G.edgeFinset.card)
    (hl : ∀ x, D ≤ G.degree x) (hu : ∀ x, G.degree x ≤ R*D) :
    ∃ S : Set (List V), (∀ l ∈ S, 2 ≤ l.length ∧ l.length ≤ k) ∧
      (∀ j, Q*chosen G S j ≤ total G ∅ j) ∧
      meets G S k ≤ factor (k-2) (mult R Q (k-2)) R * G.edgeFinset.card * (f*D)^(k-1) := by
  obtain ⟨t,rfl⟩ : ∃ t, k = t+2 := ⟨k-2,by omega⟩
  obtain ⟨S,hs,hq,hc⟩ := cap_induction G hB t R D f Q hf hg hb hl hu
  exact ⟨S,hs,hq,lemma8 G S hB t _ R D f hf hg hb hu hc⟩

theorem combine (n m k f R D C : ℕ) (hk : 2 ≤ k) (hd : n*D ≤ 2*m)
    (h : (2*m)^(2*k) ≤ (R*n)^(2*k)*2^2*(C*m*(f*D)^(k-1))) :
    m^k ≤ R^(2*k)*2^2*C*2^(k-1)*n^(k+1)*f^(k-1) := by
  by_cases hz : m = 0
  · simp [hz,show k ≠ 0 by omega]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m^k by positivity)
  calc
    _ = m^(2*k) := by rw [two_mul,pow_add]
    _ ≤ (2*m)^(2*k) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := h
    _ = R^(2*k)*2^2*C*m*n^(k+1)*f^(k-1)*(n*D)^(k-1) := by
      simp only [mul_pow]
      rw [show n^(2*k) = n^(k+1)*n^(k-1) by rw [← pow_add]; congr 1; omega]
      ring
    _ ≤ R^(2*k)*2^2*C*m*n^(k+1)*f^(k-1)*(2*m)^(k-1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ = _ := by
      rw [mul_pow,show m^k = m^(k-1)*m by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring

/-- The complete walk-counting route for approximately regular outputs.
Theorem 1 uses a separate uniform argument to handle arbitrary degrees. -/
theorem regular_bound {B : Finset (V × Sym2 V)}
    (k R D f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (hR : 1 ≤ R)
    (hB : IsBlockingSet G (2*k) (B : Set (V × Sym2 V)))
    (hb : B.card ≤ f*G.edgeFinset.card)
    (hl : ∀ x, D ≤ G.degree x) (hu : ∀ x, G.degree x ≤ R*D) :
    let Q := 4*(4*R)^k
    let C := factor (k-2) (mult R Q (k-2)) R
    G.edgeFinset.card^k ≤ R^(2*k)*2^2*C*2^(k-1)*(Fintype.card V)^(k+1)*f^(k-1) := by
  let Q := 4*(4*R)^k
  obtain ⟨S,hs,hq,hm⟩ := lemma10 G hB k R D f Q hk hf le_rfl hb hl hu
  have hn : [] ∉ S := by intro h; have := (hs [] h).1; simp at this
  have ha := (lemma6 G S k D R Q hR hl hu hn le_rfl (fun i _ => hq i) k le_rfl).1
  have hl' := lemma7 G S k D 2 R (by omega) hu ha
  have hd : Fintype.card V * D ≤ 2*G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa using (sum_le_sum (s := univ) (fun x _ => hl x))
  exact combine _ _ k f R D _ hk hd (hl'.trans (Nat.mul_le_mul_left _ hm))

end FixedStretch

namespace FixedStretch
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable

/-- Prefix-independent common interface to the actual two sorted runs. -/
theorem actual_blocking {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (w : Sym2 V → ℝ) (k f : ℕ)
    (hk : 1 ≤ k) (hw : ∀ e, 0 ≤ w e)
    (h : H = greedyOutput G w (2*k-1) f ∨ H = output G w (2*k-1) f) :
    ∃ B : Finset (V × Sym2 V), IsBlockingSet H (2*k) (B : Set (V × Sym2 V)) ∧
      B.card ≤ f * H.edgeFinset.card := by
  have he : 2*k-1+1 = 2*k := by omega
  rcases h with rfl|rfl
  · simpa only [he] using greedyOutput_blocking G w (2*k-1) f hw
  · simpa only [he] using output_blocking G w (2*k-1) f hw

theorem actual_four_walks {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (w : Sym2 V → ℝ) (k f M : ℕ)
    (hk : 2 ≤ k) (hf : 1 ≤ f) (hw : ∀ e, 0 ≤ w e)
    (h : H = greedyOutput G w (2*k-1) f ∨ H = output G w (2*k-1) f)
    (hu : ∀ x, H.degree x ≤ M) :
    (2*H.edgeFinset.card)^4 ≤ Fintype.card V ^ 4 * meets H ∅ 2 ∧
      meets H ∅ 2 ≤ 42*H.edgeFinset.card*(f*M) := by
  obtain ⟨_,hB,hc⟩ := actual_blocking G H w k f (by omega) hw h
  exact ⟨lemma3 H,lemma2 H hB M f hf (by omega) hc hu⟩

end FixedStretch
