import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Appendix C, approved worst-case reading. The numerical statement is conditional
on both inequalities from [52], with the two logarithmic powers in the cited order. -/
namespace PathDiscrepancy
open Finset
variable {R I : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The finite family can be indexed by the distinct incidence matrices in a graph class.
G is the factorization norm, H hereditary discrepancy. A absorbs a constant times
log m in G ≤ A H, B a constant times √log m in H ≤ B G. The witness lower
bound and uniform upper bound may have different polylogarithmic losses D and U. -/
theorem class_maximum (F : Finset I) (H G : I → R) (n A B D U : R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (nonneg : ∀ i ∈ F, 0 ≤ H i ∧ 0 ≤ G i)
    (comparison : ∀ i ∈ F, G i ≤ A * H i ∧ H i ≤ B * G i)
    (upper : ∀ i ∈ F, (H i)^4 ≤ U*n)
    (witness : ∃ i ∈ F, n ≤ D*(H i)^4) :
    ∃ j ∈ F, (∀ i ∈ F, G i ≤ G j) ∧ n ≤ D*B^4*(G j)^4 ∧ (G j)^4 ≤ A^4*U*n := by
  obtain ⟨i,hi,low⟩ := witness
  obtain ⟨j,hj,maximal⟩ := exists_max_image F G ⟨i,hi⟩
  refine ⟨j,hj,maximal,?_,?_⟩
  · have lower := (comparison i hi).2.trans (mul_le_mul_of_nonneg_left (maximal _ hi) hb)
    have bound := pow_le_pow_left₀ (nonneg i hi).1 lower 4
    have finish := low.trans (mul_le_mul_of_nonneg_left bound hd)
    rwa [mul_pow, ← mul_assoc] at finish
  · have bound := pow_le_pow_left₀ (nonneg j hj).2 (comparison j hj).1 4
    rw [mul_pow] at bound
    rw [mul_assoc]
    exact bound.trans (mul_le_mul_of_nonneg_left (upper _ hj) (pow_nonneg ha _))

end PathDiscrepancy
