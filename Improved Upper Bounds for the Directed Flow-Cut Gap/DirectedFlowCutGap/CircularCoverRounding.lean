import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-! Shifted cumulative rounding for cyclic interval covers of fixed cardinality. -/
namespace DirectedFlowCutGap.CircularCoverRounding

open scoped BigOperators

/-- The cumulative weight with a common denominator. Each coordinate is in
the unit interval, and the total weight around one period is an integer. -/
structure Prefix (n denominator cardinality : ℕ) where
  mass : ℕ → ℤ
  increment_nonneg : ∀ i, mass i ≤ mass (i+1)
  increment_le : ∀ i, mass (i+1) ≤ mass i + denominator
  period : ∀ i, mass (i+n) = mass i + (cardinality : ℤ)*denominator

def rounded {n D k : ℕ} (p : Prefix n D k) (shift i : ℕ) : ℤ :=
  (p.mass i + shift) / D

def coordinate {n D k : ℕ} (p : Prefix n D k) (shift i : ℕ) : ℤ :=
  rounded p shift (i+1) - rounded p shift i

private theorem add_denominator (z D : ℤ) (Dnz : D ≠ 0) :
    (z+D)/D = z/D+1 := by
  simpa only [one_mul] using Int.add_mul_ediv_right z 1 Dnz

theorem coordinate_binary {n D k : ℕ} (p : Prefix n D k) (positive : 0 < D) (shift i : ℕ) :
    coordinate p shift i = 0 ∨ coordinate p shift i = 1 := by
  have Dpos : (0 : ℤ) < D := by exact_mod_cast positive
  have lo : (p.mass i + (shift : ℤ)) / D ≤ (p.mass (i+1) + (shift : ℤ)) / D :=
    Int.ediv_le_ediv Dpos (by have := p.increment_nonneg i; omega)
  have hi : (p.mass (i+1) + (shift : ℤ)) / D ≤ (p.mass i + (shift : ℤ) + D) / D :=
    Int.ediv_le_ediv Dpos (by have := p.increment_le i; omega)
  rw [add_denominator _ _ (ne_of_gt Dpos)] at hi
  unfold coordinate rounded
  omega

theorem rounded_period {n D k : ℕ} (p : Prefix n D k) (positive : 0 < D) (shift i : ℕ) :
    rounded p shift (i+n) = rounded p shift i + k := by
  have Dnz : (D : ℤ) ≠ 0 := by exact_mod_cast positive.ne'
  unfold rounded
  rw [p.period,add_right_comm,Int.add_mul_ediv_right _ _ Dnz]

theorem coordinate_period {n D k : ℕ} (p : Prefix n D k) (positive : 0 < D) (shift i : ℕ) :
    coordinate p shift (i+n) = coordinate p shift i := by
  unfold coordinate
  rw [Nat.add_right_comm i n 1,rounded_period p positive,rounded_period p positive]
  omega

private theorem telescope {n D k : ℕ} (p : Prefix n D k) (shift start length : ℕ) :
    (∑ l ∈ Finset.range length, coordinate p shift (start+l)) =
      rounded p shift (start+length) - rounded p shift start := by
  induction length with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,ih,coordinate,Nat.add_assoc]
    omega

theorem count_in_period {n D k : ℕ} (p : Prefix n D k) (positive : 0 < D) (shift start : ℕ) :
    (∑ l ∈ Finset.range n, coordinate p shift (start+l)) = k := by
  rw [telescope,rounded_period p positive]
  omega

/-- If the circular interval has fractional mass at least one, every
shifted rounding selects at least one coordinate in that interval. -/
theorem interval_count_positive {n D k : ℕ} (p : Prefix n D k) (positive : 0 < D)
    (shift start length : ℕ) (covers : p.mass start + D ≤ p.mass (start+length)) :
    1 ≤ ∑ l ∈ Finset.range length, coordinate p shift (start+l) := by
  have Dpos : (0 : ℤ) < D := by exact_mod_cast positive
  have compares : (p.mass start + (shift : ℤ) + D) / D ≤
      (p.mass (start+length) + (shift : ℤ)) / D :=
    Int.ediv_le_ediv Dpos (by omega)
  rw [add_denominator _ _ (ne_of_gt Dpos)] at compares
  rw [telescope]
  unfold rounded
  omega

/-- Uniform shifts reproduce the original coordinate numerators exactly. -/
theorem sum_coordinate_over_shifts {n D k : ℕ} (p : Prefix n D k) (positive : 0 < D) (i : ℕ) :
    (∑ shift ∈ Finset.range D, coordinate p shift i) = p.mass (i+1) - p.mass i := by
  simp only [coordinate,rounded,Finset.sum_sub_distrib,Int.sum_range_add_ediv _ positive]

end DirectedFlowCutGap.CircularCoverRounding
