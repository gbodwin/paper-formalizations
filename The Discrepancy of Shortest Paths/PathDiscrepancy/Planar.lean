import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! arXiv:2401.15781v4 pp. 28–30. The ordered ring may in particular be ℝ. -/
namespace PathDiscrepancy
open Finset
variable {R I : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Claim 6.7, numerical comparison after adding W to every subdivided edge.
The unshifted reference path costs less than W, the competing path costs ≥ 0. -/
theorem extraHop {w v W : R} {m n : ℕ} (hw : w < W) (hv : 0 ≤ v)
    (hp : 0 < W) (hm : m < n) : w + m * W < v + n * W := by
  calc
    w + m * W < W + m * W := add_lt_add_left hw _
    _ = ((m + 1 : ℕ) : R) * W := by rw [Nat.cast_add, Nat.cast_one]; ring
    _ ≤ n * W := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hp.le
    _ ≤ v + n * W := le_add_of_nonneg_left hv

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem center (s : Finset I) (a x : I → R) (b : R) :
    ∑ i ∈ s, a i * (x i - b)^2 =
      (∑ i ∈ s, a i * x i ^ 2) - 2*b*(∑ i ∈ s, a i * x i) + b^2*(∑ i ∈ s, a i) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

/-- Proposition 6.9, with the converse equality condition proved on p. 29. -/
theorem weightedSquares (s : Finset I) (a x y : I → R) (b : R)
    (pos : ∀ i ∈ s, 0 < a i) (near : ∀ i ∈ s, |y i - b| ≤ |x i - b|)
    (disp : ∑ i ∈ s, a i * x i = ∑ i ∈ s, a i * y i) :
    (∑ i ∈ s, a i * y i ^ 2) ≤ ∑ i ∈ s, a i * x i ^ 2 ∧
    ((∑ i ∈ s, a i * y i ^ 2) = ∑ i ∈ s, a i * x i ^ 2 ↔
      ∀ i ∈ s, |y i - b| = |x i - b|) := by
  have h : ∀ i ∈ s, a i * (y i - b)^2 ≤ a i * (x i - b)^2 :=
    fun i hi => mul_le_mul_of_nonneg_left (sq_le_sq.mpr (near i hi)) (pos i hi).le
  have le := sum_le_sum h
  have eq := sum_eq_sum_iff_of_le h
  rw [center, center, disp, add_le_add_iff_right, sub_le_sub_iff_right] at le
  rw [center, center, disp, add_left_inj, sub_left_inj] at eq
  refine ⟨le, eq.trans ?_⟩
  exact forall_congr' (fun i => forall_congr' fun hi =>
    (mul_right_inj' (pos i hi).ne').trans (sq_eq_sq_iff_abs_eq_abs _ _))

/-- Lemma 6.5, final strict inequality once both competitors traverse each layer once. -/
theorem strictEnergy (s : Finset I) (a x y : I → R) (b : R)
    (pos : ∀ i ∈ s, 0 < a i) (near : ∀ i ∈ s, |y i - b| ≤ |x i - b|)
    (disp : ∑ i ∈ s, a i * x i = ∑ i ∈ s, a i * y i)
    (diff : ∃ i ∈ s, |y i - b| < |x i - b|) :
    (∑ i ∈ s, a i * y i ^ 2) < ∑ i ∈ s, a i * x i ^ 2 := by
  obtain ⟨le, eq⟩ := weightedSquares s a x y b pos near disp
  obtain ⟨i, hi, lt⟩ := diff
  exact lt_of_le_of_ne le (fun e => lt.ne (eq.mp e i hi))

end PathDiscrepancy
