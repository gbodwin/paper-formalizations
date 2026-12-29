import PathDiscrepancy.Partial
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-! §§9 and D. Deterministic decoding step in the cited reconstruction argument.
Binary vectors are extended by zero off the hard restriction. -/
namespace PathDiscrepancy
open Finset
variable {V I : Type*} [DecidableEq V]

def deltaSet (Y : Finset V) (x y : V → Bool) : Finset V :=
  Y.filter fun v => x v ≠ y v

def query (Y A : Finset V) (x : V → Bool) : ℤ :=
  ∑ v ∈ Y, incidence A v * (if x v then 1 else 0)

theorem query_difference (Y A : Finset V) (x y : V → Bool) :
    query Y A x - query Y A y = linearAnswer (deltaSet Y x y) A x := by
  rw [query,query, ← sum_sub_distrib, linearAnswer, deltaSet, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  cases hx : x v <;> cases hy : y v <;> simp [sign]

/-- A witness to the failure of partial coloring is a set of input columns on
which all binary vectors at Hamming distance at least |Y|/k have separated answers. -/
theorem separated {P : Finset I} {row : I → Finset V} {S : Finset V} {k d : ℕ}
    (hard : ¬ partialBound P row S k d) :
    ∃ Y ⊆ S, ∀ x y : V → Bool, Y.card ≤ k * (deltaSet Y x y).card →
      ∃ i ∈ P, d < (query Y (row i) x - query Y (row i) y).natAbs := by
  unfold partialBound at hard
  push Not at hard
  obtain ⟨Y,hY,bad⟩ := hard
  refine ⟨Y,hY,fun x y far => ?_⟩
  have impossible := bad (deltaSet Y x y) (filter_subset _ _) far
  by_contra! h
  apply impossible
  refine ⟨x, fun i hi => ?_⟩
  rw [← query_difference]
  exact h _ hi

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- An accurate vector of answers cannot simultaneously fit two far inputs.
The strict half-threshold avoids the equality defect in Lemma 9.5 as printed. -/
theorem decode_close {P : Finset I} {row : I → Finset V} {Y : Finset V} {k d : ℕ}
    (sep : ∀ x y : V → Bool, Y.card ≤ k * (deltaSet Y x y).card →
      ∃ i ∈ P, d < (query Y (row i) x - query Y (row i) y).natAbs)
    (x y : V → Bool) (out : I → R)
    (good : ∀ i ∈ P, 2 * |(query Y (row i) x : R) - out i| ≤ (d : R))
    (fits : ∀ i ∈ P, 2 * |(query Y (row i) y : R) - out i| ≤ (d : R)) :
    k * (deltaSet Y x y).card < Y.card := by
  by_contra! far
  obtain ⟨i, hi, h⟩ := sep x y far
  have gt : (d : R) < |(query Y (row i) x : R) - (query Y (row i) y : R)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    rw [← Int.cast_natCast, Int.cast_lt]
    simpa using (Int.ofNat_lt.mpr h)
  have triangle := abs_sub_le (query Y (row i) x : R) (out i) (query Y (row i) y : R)
  rw [abs_sub_comm (out i)] at triangle
  linarith [good i hi, fits i hi]

/-- Pure parameter arithmetic for neighbor counting. The normalized Hamming
ball radius m satisfies k*m < n, the input length is at least k, the privacy
multiplier is at most 2, and k is chosen large compared with 1/success. -/
theorem privacy_constants {n m k success delta mult : R}
    (hn : 0 < n) (hk : 1 ≤ k) (hk' : k ≤ n) (hm : 0 ≤ m)
    (rad : k*m < n) (prob : success ≤ 1)
    (scale : 6 ≤ k*success) (privacy : k*delta ≤ 1) (eps : mult ≤ 2) :
    mult * (m+1) + n*delta < (n-m)*success := by
  have kp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  apply lt_of_mul_lt_mul_left _ kp.le
  have e := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right eps (by linarith : 0 ≤ m+1)) kp.le
  have d := mul_le_mul_of_nonneg_left privacy hn.le
  have s := mul_le_mul_of_nonneg_left scale hn.le
  have z := mul_le_mul_of_nonneg_left prob (mul_nonneg kp.le hm)
  linarith

end PathDiscrepancy
