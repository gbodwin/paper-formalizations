import DirectedFlowCutGap.BinaryRawRational
import Mathlib.Data.NNRat.Floor

/-! Obtain clipped scaled coordinates by comparing the stored fraction fields
and using binary multiplication and division. -/
namespace DirectedFlowCutGap.MeasuredClippedCoordinate

open scoped NNRat
open BinaryRational (Fraction StoredBounded)
open BinaryArithmetic (Bits value)
open BinaryArithmetic (lessEqual lessEqual_spec mulCanonical canonical_values canonical_charges)
open BinaryDivision (divide divide_spec divide_charge_bound)

def clipped (d : Option ℚ≥0) : ℚ≥0 := min 1 (d.getD 1)

def coordinate (period : Bits) (distance : Option Fraction) : Nat × Nat :=
  match distance with
  | none =>
    let whole := BinaryNaturalView.decode period
    (whole.1,whole.2+4)
  | some q =>
    let small := lessEqual q.num q.den
    if small.1 then
      let product := mulCanonical period q.num
      let divided := divide product.1 q.den
      let output := BinaryNaturalView.decode divided.quotient
      (output.1,small.2+product.2+divided.steps+output.2+8)
    else
      let whole := BinaryNaturalView.decode period
      (whole.1,small.2+whole.2+8)

private theorem fraction_le_one (q : Fraction) :
    (BinaryRational.decode q).value ≤ 1 ↔ value q.num ≤ value q.den := by
  have den : 0 < (value q.den : ℚ≥0) := by exact_mod_cast q.den_pos
  change (value q.num : ℚ≥0) / value q.den ≤ 1 ↔ _
  rw [div_le_iff₀ den,one_mul]
  exact_mod_cast (Iff.rfl : value q.num ≤ value q.den ↔ value q.num ≤ value q.den)

theorem coordinate_value (period : Bits) (distance : Option Fraction) :
    (coordinate period distance).1 =
      ⌊(value period : ℚ≥0)*clipped (distance.map fun q => (BinaryRational.decode q).value)⌋₊ := by
  cases distance with
  | none => simp [coordinate,clipped,BinaryNaturalView.decode_value]
  | some q =>
    unfold coordinate
    dsimp only
    split
    · rename_i small
      have fits := (fraction_le_one q).mpr ((lessEqual_spec q.num q.den).1.mp small)
      simp only [BinaryNaturalView.decode_value,divide_spec,canonical_values,clipped,Option.map_some,
        Option.getD_some,min_eq_right fits]
      change value period*value q.num/value q.den =
        ⌊(value period : ℚ≥0)*((value q.num : ℚ≥0)/value q.den)⌋₊
      rw [← mul_div_assoc,← Nat.cast_mul,NNRat.floor_natCast_div_natCast]
    · rename_i notSmall
      have exceeds : 1 ≤ (BinaryRational.decode q).value :=
        le_of_not_ge (fun h => notSmall ((lessEqual_spec _ _).1.mpr ((fraction_le_one q).mp h)))
      simp [BinaryNaturalView.decode_value,clipped,min_eq_left exceeds]

private theorem product_width (xs ys : Bits) :
    (mulCanonical xs ys).1.length ≤ xs.length+ys.length := by
  rw [(canonical_values xs ys).2.2.2,Nat.size_le, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (BinaryArithmetic.value_lt xs) ((BinaryArithmetic.value_lt ys).le)
    (Nat.two_pow_pos _)

def budget (width : Nat) : Nat :=
  64*(width+1)+1552*(width+1)^2+8

theorem coordinate_paid {period : Bits} {distance : Option Fraction} {width : Nat}
    (periodFit : period.length ≤ width)
    (fits : ∀ q, distance = some q → period.length+max q.num.length q.den.length ≤ width) :
    (coordinate period distance).2 ≤ budget width := by
  have whole := (BinaryNaturalView.decode_paid period).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right periodFit 1) 2))
  cases distance with
  | none => simp only [coordinate,budget]; omega
  | some q =>
    have both := fits q rfl
    have num : q.num.length ≤ width := (le_max_left _ _).trans (le_of_add_le_right both)
    have den : q.den.length ≤ width := (le_max_right _ _).trans (le_of_add_le_right both)
    have compare := (lessEqual_spec q.num q.den).2
    have product := (canonical_charges periodFit num).2
    let prod := (mulCanonical period q.num).1
    have prodFit : prod.length ≤ width :=
      (product_width period q.num).trans ((Nat.add_le_add_left (le_max_left _ _) _).trans both)
    have division := divide_charge_bound prodFit den
    let output := (divide prod q.den).quotient
    have outWidth : output.length ≤ width := by
      rw [(divide_spec prod q.den).2.2.1]
      exact (Nat.size_le_size (Nat.div_le_self _ _)).trans
        ((Nat.size_le.mpr (BinaryArithmetic.value_lt prod)).trans prodFit)
    have decode := (BinaryNaturalView.decode_paid output).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right outWidth 1) 2))
    unfold coordinate budget
    dsimp only
    split
    · change (lessEqual q.num q.den).2+(mulCanonical period q.num).2+(divide prod q.den).steps+
        (BinaryNaturalView.decode output).2+8 ≤ _
      omega
    · omega

end DirectedFlowCutGap.MeasuredClippedCoordinate
