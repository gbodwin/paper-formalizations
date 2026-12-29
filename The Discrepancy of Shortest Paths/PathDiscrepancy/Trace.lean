import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! arXiv:2401.15781v4, equation (5.1) and Appendix A. -/
namespace PathDiscrepancy
open Finset
section Gram
variable {I V : Type*} {R : Type*} [CommSemiring R]

def gram (P : Finset I) (A : I → V → R) (u v : V) : R :=
  ∑ i ∈ P, A i u * A i v

/-- Trace of AᵀA counts incidences. Idempotence is automatic for zero-one entries. -/
theorem trace_incidence (P : Finset I) (S : Finset V) (A : I → V → R)
    (binary : ∀ i ∈ P, ∀ u ∈ S, A i u = 0 ∨ A i u = 1)
    (L : R) (size : ∀ i ∈ P, ∑ u ∈ S, A i u = L) :
    ∑ u ∈ S, gram P A u u = P.card * L := by
  unfold gram
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ P, L := by
      refine sum_congr rfl fun i hi => ?_
      rw [← size i hi]
      apply sum_congr rfl
      intro u hu
      rcases binary i hi u hu with e|e <;> simp [e]
    _ = _ := by simp [nsmul_eq_mul]

/-- Ordered pairs with repetition. This is a count of closed walks for zero-one A. -/
theorem trace_square (P : Finset I) (S : Finset V) (A : I → V → R) :
    (∑ u ∈ S, ∑ v ∈ S, gram P A u v * gram P A v u) =
    ∑ i ∈ P, ∑ u ∈ S, ∑ v ∈ S, A i u * A i v * gram P A u v := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul]
  have symm : gram P A v u = gram P A u v :=
    sum_congr rfl (fun i _ => mul_comm (A i v) (A i u))
  rw [symm]
  rfl

end Gram
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Appendix A, pp. 39–40. The two starts give complementary horizontal contributions.
The top and bottom all-horizontal path sums are t and b. -/
theorem ladderWitness (x z₁ z₂ t b D : R)
    (cover : z₁ + z₂ = t + b) (h₁ : |x + z₁| ≤ D) (h₂ : |x + z₂| ≤ D)
    (ht : |t| ≤ D) (hb : |b| ≤ D) : |x| ≤ 2 * D := by
  rw [abs_le] at h₁ h₂ ht hb ⊢
  constructor <;> linarith

/-- Proposition 5.11, solution of the displayed recurrence with both subproblems
strictly smaller. This does not assert that the recursive subwords are original paths. -/
theorem recurrence (f : ℕ → ℕ) (zero : f 0 = 0) (one : f 1 ≤ 2)
    (split : ∀ k, 1 < k → ∃ i j, 0 < i ∧ 0 < j ∧ i+j=k ∧ f k ≤ f i + f j + 2)
    (k : ℕ) : f k ≤ 4*k := by
  suffices ∀ n, 0 < n → f n + 2 ≤ 4*n by
    by_cases h : 0 < k
    · have := this k h; omega
    · have : k = 0 := by omega
      simp [this, zero]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : 1 < n
    · obtain ⟨i,j,hi,hj,hs,hsplit⟩ := split n h
      have := ih i (by omega) hi
      have := ih j (by omega) hj
      omega
    · have : n = 1 := by omega
      subst n
      omega

end PathDiscrepancy
