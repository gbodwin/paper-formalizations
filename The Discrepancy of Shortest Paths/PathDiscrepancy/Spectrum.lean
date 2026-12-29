import PathDiscrepancy.Lower
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! §8. Use all eigenvalues above the level T/(4n). Their actual cardinality
is an integer in the range of Lemma 8.1. The rows are indexed, so equal
incidence rows after restricting columns are counted with multiplicity. -/
namespace PathDiscrepancy.RMS
open Finset
universe u v
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem spectrum {T Q : R} {n : ℕ} (hn : 0 < n) (ht : 0 < T)
    (f : ℕ → R) (first : ∑ i ∈ range n, f i = T)
    (second : ∑ i ∈ range n, f i ^ 2 = Q) :
    ∃ A ⊆ range n, A.Nonempty ∧
      (∀ i ∈ A, T ≤ 4*(n:R)*f i) ∧ T^2 ≤ 2*(A.card:R)*Q := by
  let A := (range n).filter (fun i => T ≤ 4*(n:R)*f i)
  have sub : A ⊆ range n := filter_subset _ _
  let D := range n \ A
  have np : 0 < (n:R) := Nat.cast_pos.mpr hn
  have tiny : 4*(n:R)*(∑ i ∈ D, f i) ≤ n*T := by
    rw [mul_sum]
    apply le_trans (b := ∑ _i ∈ D, T)
    · apply sum_le_sum
      intro i hi
      obtain ⟨m,notin⟩ := mem_sdiff.mp hi
      exact le_of_not_ge fun h => notin (mem_filter.mpr ⟨m,h⟩)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ ht.le
    exact Nat.cast_le.mpr ((card_le_card (show D ⊆ range n from sdiff_subset)).trans
      (card_range n).le)
  have sumD : (∑ i ∈ D, f i) + ∑ i ∈ A, f i = T :=
    (sum_sdiff sub).trans first
  have many : 3*T ≤ 4*(∑ i ∈ A, f i) := by
    have low : 4*(∑ i ∈ D, f i) ≤ T := by
      apply le_of_mul_le_mul_left _ np
      linarith only [tiny]
    linarith only [sumD,low]
  have ne : A.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at many
    linarith
  refine ⟨A,sub,ne,fun _ h => (mem_filter.mp h).2,?_⟩
  have cs : (∑ i ∈ A, f i)^2 ≤ (A.card:R) * ∑ i ∈ A, f i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:R)) f
  have sq : (∑ i ∈ A, f i^2) ≤ Q := by
    rw [← second]
    exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg (f i))
  have bound := cs.trans (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg A.card))
  have sqMany := pow_le_pow_left₀ (mul_nonneg (by exact_mod_cast (by decide : (0:ℕ) ≤ 3) : (0:R) ≤ 3) ht.le) many 2
  linarith only [sqMany,bound,sq_nonneg T]

variable {X : Type u} {I : Type v} [DecidableEq X]

def squares (P : Finset I) (row : I → Finset X) (Y : Finset X) (c : X → Bool) : ℕ :=
  ∑ i ∈ P, (linearAnswer Y (row i) c).natAbs^2

/-- External spectral input. Take R to be the reals. Eigenvalues of the Gram
matrix have the indicated first two moments. For any nonempty subset above
the threshold use [45], Lemma 8.1 of the pinned paper, at k = |A|, clearing
the denominator in RMS and using 32πe² ≤ 1152. The integer inequality
below has no rounding of the eigenvalue index. -/
def LarsenSpectral (R : Type*) [Field R] [LinearOrder R] : Prop :=
  ∀ {V : Type u} {J : Type v} [DecidableEq V] (P : Finset J) (S : Finset V)
    (row : J → Finset V), (∀ i ∈ P, row i ⊆ S) → S.card ≤ P.card →
    0 < traceOne P S row →
    ∃ f : ℕ → R,
      (∑ i ∈ range S.card, f i = (traceOne P S row : R)) ∧
      (∑ i ∈ range S.card, f i^2 = (traceTwo P S row : R)) ∧
      ∀ A ⊆ range S.card, A.Nonempty → (∀ i ∈ A, (traceOne P S row : R) ≤ 4*S.card*f i) →
        ∃ Y ⊆ S, ∀ c, A.card^2 * traceOne P S row ≤
          1152 * S.card^2 * squares P row Y c

theorem rms_trace (ext : LarsenSpectral.{u,v,_} R)
    {P : Finset I} {S : Finset X} {row : I → Finset X} (inside : ∀ i ∈ P, row i ⊆ S)
    (wide : S.card ≤ P.card) (hn : 0 < S.card) (ht : 0 < traceOne P S row) :
    ∃ Y ⊆ S, ∀ c, (traceOne P S row)^5 ≤
      4608 * (S.card * traceTwo P S row)^2 * squares P row Y c := by
  obtain ⟨f,hf,hq,h⟩ := ext P S row inside wide ht
  obtain ⟨A,sub,ne,threshold,ratio⟩ :=
    spectrum hn (Nat.cast_pos.mpr ht) f hf hq
  obtain ⟨Y,hy,hard⟩ := h A sub ne threshold
  have rank : (traceOne P S row)^2 ≤ 2*A.card*traceTwo P S row := by
    apply (Nat.cast_le (α := R)).mp
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using ratio
  refine ⟨Y,hy,fun c => ?_⟩
  calc
    _ = ((traceOne P S row)^2)^2 * traceOne P S row := by ring
    _ ≤ (2*A.card*traceTwo P S row)^2 * traceOne P S row :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rank _)
    _ = 4*(traceTwo P S row)^2 * (A.card^2 * traceOne P S row) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (hard c)).trans (le_of_eq (by ring))

end PathDiscrepancy.RMS
