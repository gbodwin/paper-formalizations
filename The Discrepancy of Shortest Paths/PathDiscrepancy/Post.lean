import PathDiscrepancy.Events

/-! Reduction from arbitrary output laws to the finite neighbor count.
Only the finitely many accuracy events have to be measurable. -/
namespace PathDiscrepancy.Reconstruction
open Finset
variable {V Ω R : Type*} [Fintype V] [DecidableEq V] {E : Events Ω}
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem no_release (μ : Word V → Prob E R) (A : Word V → Set Ω) (m : ℕ) (a δ s : R)
    (meas : ∀ x, E.ok (A x)) (success : ∀ x, s ≤ (μ x).val (A x))
    (dp : ∀ x i B, E.ok B → (μ x).val B ≤ a * (μ (flip i x)).val B + δ)
    (close : ∀ x y o, o ∈ A x → o ∈ A y → (wrong x y).card ≤ m)
    (ha : 0 ≤ a) (hm : m ≤ Fintype.card V)
    (lim : a * ((m : R)+1) + (Fintype.card V : R)*δ <
      ((Fintype.card V : R)-m)*s) : False := by
  classical
  let f := fun o => pick (candidates A o)
  let law := fun x y => (μ x).val {o | f o = y}
  have measurable : ∀ y, E.ok {o | f o = y} := pick_event (μ default) A meas
  have eq : ∀ x B, E.ok {o | f o ∈ B} ∧
      (μ x).val {o | f o ∈ B} = mass law x B :=
    fun x B => (μ x).fibers f measurable B
  refine no_decoder law m a δ s (fun x y => (μ x).nonneg _ (measurable y)) ?_ ha ?_ ?_ hm lim
  · intro x
    have norm := (eq x univ).2.symm
    simpa [mass,(μ x).whole] using norm
  · intro x i B
    rw [← (eq x B).2,← (eq (flip i x) B).2]
    exact dp x i _ (eq x B).1
  · intro x
    rw [← (eq x _).2]
    apply (success x).trans
    apply (μ x).mono _ _ (meas x) (eq x _).1
    intro o ho
    exact mem_filter.mpr ⟨mem_univ _,close x (f o) o ho (pick_match A o x ho)⟩

theorem radius {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    ∃ m ≤ n, k*m < n ∧ ∀ j, k*j < n → j ≤ m := by
  refine ⟨(n-1)/k, (Nat.div_le_self _ _).trans (by omega),?_,?_⟩
  · have h := Nat.mul_div_le (n-1) k
    omega
  intro j h
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [Nat.mul_comm]
  omega

theorem reconstruction (μ : Word V → Prob E R) (A : Word V → Set Ω) (k : ℕ) (a δ s : R)
    (meas : ∀ x, E.ok (A x)) (success : ∀ x, s ≤ (μ x).val (A x))
    (dp : ∀ x i B, E.ok B → (μ x).val B ≤ a * (μ (flip i x)).val B + δ)
    (close : ∀ x y o, o ∈ A x → o ∈ A y → k * (wrong x y).card < Fintype.card V)
    (hk : 0 < k) (hn : k ≤ Fintype.card V) (ha : 0 ≤ a) (eps : a ≤ 2)
    (prob : s ≤ 1) (scale : 6 ≤ (k:R)*s) (privacy : (k:R)*δ ≤ 1) : False := by
  obtain ⟨m,hm,rad,h⟩ := radius hk hn
  refine no_release μ A m a δ s meas success dp
    (fun x y o hx hy => h _ (close x y o hx hy)) ha hm ?_
  apply privacy_constants (k := (k:R)) _ _ _ (Nat.cast_nonneg _) _ prob scale privacy eps
  · exact Nat.cast_pos.mpr (hk.trans_le hn)
  · simpa using (Nat.cast_le (α := R)).mpr (show 1 ≤ k from hk)
  · exact Nat.cast_le.mpr hn
  · rw [← Nat.cast_mul]
    exact Nat.cast_lt.mpr rad

end PathDiscrepancy.Reconstruction
