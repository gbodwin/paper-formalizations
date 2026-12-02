import DirectedFlowCutGap.BinaryNaturalOperations

/-! The charged arithmetic for a rational precision choice. Cross products,
saturating subtraction and ceiling division avoid normalizing a rational
difference or ratio. -/
namespace DirectedFlowCutGap.MeasuredPrecisionGap

open scoped NNRat
open BinaryArithmetic (Bits value)
open RawNonnegativeRational (Code)

private def subtract (a b : Nat) : Nat × Nat :=
  let lhs := BinaryNaturalView.encode a
  let rhs := BinaryNaturalView.encode b
  let difference := BinaryDivision.sub lhs.1 rhs.1
  let decoded := BinaryNaturalView.decode difference.1
  (decoded.1, lhs.2 + rhs.2 + difference.2 + decoded.2 + 8)

private theorem subtract_value (a b : Nat) : (subtract a b).1 = a - b := by
  simp only [subtract, BinaryNaturalView.decode_value, (BinaryDivision.sub_spec ..).1,
    BinaryNaturalView.encode_value]

private def subtractBudget (b : Nat) : Nat := 48 * (b + 1)^2 + 64 * (2*b + 1) + 8

private theorem subtract_paid {a b width : Nat} (lhs : a.size ≤ width) (rhs : b.size ≤ width) :
    (subtract a b).2 ≤ subtractBudget width := by
  let l := BinaryNaturalView.encode a
  let r := BinaryNaturalView.encode b
  let d := BinaryDivision.sub l.1 r.1
  have lLength : l.1.length ≤ width := by
    simpa only [l, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using lhs
  have rLength : r.1.length ≤ width := by
    simpa only [r, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using rhs
  have sub := BinaryDivision.sub_spec l.1 r.1
  have dLength : d.1.length ≤ width := by
    change (BinaryDivision.sub l.1 r.1).1.length ≤ width
    rw [sub.2.1, show value l.1 = a from BinaryNaturalView.encode_value a,
      show value r.1 = b from BinaryNaturalView.encode_value b]
    exact (Nat.size_le_size (Nat.sub_le a b)).trans lhs
  have lPaid := (BinaryNaturalView.encode_paid a).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right lhs 1) 2))
  have rPaid := (BinaryNaturalView.encode_paid b).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right rhs 1) 2))
  have dPaid := (BinaryNaturalView.decode_paid d.1).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right dLength 1) 2))
  change l.2 + r.2 + d.2 + (BinaryNaturalView.decode d.1).2 + 8 ≤ subtractBudget width
  have subPaid := sub.2.2
  change d.2 ≤ _ at subPaid
  change l.2 ≤ 16 * (width + 1)^2 at lPaid
  change r.2 ≤ 16 * (width + 1)^2 at rPaid
  unfold subtractBudget
  omega

def choose (budget boundary : Code) : Nat × Nat :=
  let numerator := BinaryNaturalOperations.mul budget.num boundary.den
  let other := BinaryNaturalOperations.mul boundary.num budget.den
  let gap := subtract other.1 numerator.1
  let ceiling := BinaryNaturalOperations.ceilDiv numerator.1 gap.1
  let precision := BinaryNaturalOperations.add ceiling.1 1
  (precision.1, numerator.2 + other.2 + gap.2 + ceiling.2 + precision.2 + 8)

private theorem choose_nat (budget boundary : Code) :
    (choose budget boundary).1 =
      (budget.num * boundary.den ⌈/⌉ (boundary.num * budget.den - budget.num * boundary.den)) + 1 := by
  simp only [choose, BinaryNaturalOperations.add_value, BinaryNaturalOperations.ceilDiv_value, subtract_value,
    BinaryNaturalOperations.mul_value]

private theorem cast_value (q : Code) : (q.value : ℚ) = (q.num : ℚ) / (q.den : ℚ) := by
  simp only [Code.value, NNRat.coe_div, NNRat.coe_natCast]

theorem choose_value (budget boundary : Code) :
    (choose budget boundary).1 = ⌈(budget.value : ℚ) / ((boundary.value : ℚ) - (budget.value : ℚ))⌉₊ + 1 := by
  rw [choose_nat]
  apply congrArg (fun k : Nat => k+1)
  let u := budget.num * boundary.den
  let v := boundary.num * budget.den
  change u ⌈/⌉ (v-u) = _
  by_cases positive : u < v
  · have gapPos := Nat.sub_pos_of_lt positive
    have budgetDen : (budget.den : ℚ) ≠ 0 := by exact_mod_cast budget.positive_den.ne'
    have boundaryDen : (boundary.den : ℚ) ≠ 0 := by exact_mod_cast boundary.positive_den.ne'
    have gapDen : ((v-u : Nat) : ℚ) ≠ 0 := by exact_mod_cast gapPos.ne'
    have exactGap : (boundary.value : ℚ) - (budget.value : ℚ) =
        ((v-u : Nat) : ℚ) / ((boundary.den : ℚ) * (budget.den : ℚ)) := by
      rw [cast_value, cast_value, Nat.cast_sub positive.le]
      simp only [u, v, Nat.cast_mul]
      field_simp [budgetDen, boundaryDen]
    have ratio : (budget.value : ℚ) / ((boundary.value : ℚ) - (budget.value : ℚ)) =
        (u : ℚ) / ((v-u : Nat) : ℚ) := by
      rw [exactGap, cast_value]
      simp only [u, Nat.cast_mul]
      field_simp [budgetDen, boundaryDen, gapDen]
    rw [ratio]
    apply eq_of_forall_ge_iff
    intro k
    have realGap : (0 : ℚ) < ((v-u : Nat) : ℚ) := by exact_mod_cast gapPos
    rw [ceilDiv_le_iff_le_mul gapPos, Nat.ceil_le, div_le_iff₀ realGap]
    norm_cast
    rw [Nat.mul_comm]
  · have before : boundary.le budget = true := by
      exact decide_eq_true (show v ≤ u from le_of_not_gt positive)
    have order := (Code.le_eq_true boundary budget).mp before
    have same : (boundary.value : ℚ) - (budget.value : ℚ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast order)
    have sign : (0 : ℚ) ≤ (budget.value : ℚ) := budget.value.coe_nonneg
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt positive), ceilDiv_zero,
      Nat.ceil_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos sign same)]

private theorem ceilDiv_le_numerator (a b : Nat) : a ⌈/⌉ b ≤ a := by
  by_cases positive : 0 < b
  · apply (ceilDiv_le_iff_le_mul positive).mpr
    exact calc
      a = 1 * a := (Nat.one_mul a).symm
      _ ≤ b * a := Nat.mul_le_mul_right a positive
  · have zero : b = 0 := by omega
    simp only [zero, ceilDiv_zero, Nat.zero_le]

def budget (b : Nat) : Nat :=
  2 * (BinaryRawRational.budget (b+1) + 4) + subtractBudget (2*b+1) +
    (2 * BinaryRawRational.budget (2*(2*b+1)) + 4) + (BinaryRawRational.budget (2*b+1) + 4) + 8

theorem choose_paid {input boundary : Code} {b : Nat} (inputFits : input.Bounded b) (boundaryFits : boundary.Bounded b) :
    (choose input boundary).2 ≤ budget b := by
  let u := BinaryNaturalOperations.mul input.num boundary.den
  let v := BinaryNaturalOperations.mul boundary.num input.den
  let gap := subtract v.1 u.1
  let ceiling := BinaryNaturalOperations.ceilDiv u.1 gap.1
  have fields := Code.comparison_intermediates inputFits boundaryFits
  have uWidth : u.1.size ≤ 2*b+1 := by
    rw [show u.1 = input.num * boundary.den from BinaryNaturalOperations.mul_value .., two_mul]
    exact (Nat.size_le_size fields.1).trans_eq Nat.size_pow
  have vWidth : v.1.size ≤ 2*b+1 := by
    rw [show v.1 = boundary.num * input.den from BinaryNaturalOperations.mul_value .., two_mul]
    exact (Nat.size_le_size fields.2).trans_eq Nat.size_pow
  have gapWidth : gap.1.size ≤ 2*b+1 := by
    rw [show gap.1 = v.1 - u.1 from subtract_value ..]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans vWidth
  have ceilWidth : ceiling.1.size ≤ 2*b+1 := by
    rw [show ceiling.1 = u.1 ⌈/⌉ gap.1 from BinaryNaturalOperations.ceilDiv_value ..]
    exact (Nat.size_le_size (ceilDiv_le_numerator ..)).trans uWidth
  have oneWidth : (1 : Nat).size ≤ 2*b+1 := by simp
  have ab := Code.bounded_bits inputFits
  have cb := Code.bounded_bits boundaryFits
  have uPaid : u.2 ≤ BinaryRawRational.budget (b+1)+4 := BinaryNaturalOperations.mul_paid ab.1 cb.2
  have vPaid : v.2 ≤ BinaryRawRational.budget (b+1)+4 := BinaryNaturalOperations.mul_paid cb.1 ab.2
  have gapPaid : gap.2 ≤ subtractBudget (2*b+1) := subtract_paid vWidth uWidth
  have ceilPaid : ceiling.2 ≤ 2*BinaryRawRational.budget (2*(2*b+1))+4 :=
    BinaryNaturalOperations.ceilDiv_paid uWidth gapWidth
  have added := BinaryNaturalOperations.add_paid ceilWidth oneWidth
  change u.2 + v.2 + gap.2 + ceiling.2 + (BinaryNaturalOperations.add ceiling.1 1).2 + 8 ≤ _
  unfold budget
  omega

theorem choose_width {input boundary : Code} {b : Nat} (inputFits : input.Bounded b) (boundaryFits : boundary.Bounded b) :
    (choose input boundary).1.size ≤ 2*b+2 := by
  rw [choose_nat]
  have count := ceilDiv_le_numerator (input.num * boundary.den)
    (boundary.num * input.den - input.num * boundary.den)
  have cross := (Code.comparison_intermediates inputFits boundaryFits).1
  have bound : input.num * boundary.den + 1 ≤ 2^(b+b+1) := by
    rw [pow_succ]
    have one : 1 ≤ (2 : Nat)^(b+b) := Nat.one_le_two_pow
    omega
  have result := (Nat.add_le_add_right count 1).trans bound
  have width := (Nat.size_le_size result).trans_eq Nat.size_pow
  simpa only [two_mul, Nat.add_assoc] using width

end DirectedFlowCutGap.MeasuredPrecisionGap
