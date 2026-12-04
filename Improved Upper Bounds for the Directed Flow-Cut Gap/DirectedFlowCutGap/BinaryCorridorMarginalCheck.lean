import DirectedFlowCutGap.BinaryFractionalWalkBounds

/-! Check a marginal by comparing the count with the binary allowance times
its original stored fraction. Both natural arguments arrive as bit words. -/
namespace DirectedFlowCutGap.BinaryCorridorMarginalCheck

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded decode)

private def integral (word : Bits) : Fraction := ⟨word, [true], by decide⟩

private theorem integral_value (word : Bits) : (decode (integral word)).value = (value word : ℚ≥0) := by
  simp [decode, integral, RawNonnegativeRational.Code.value, BinaryArithmetic.value]

/-- Return the exact nonnegative-rational comparison and its modeled charge. -/
def compare (count allowance : Bits) (weight : Fraction) : Bool × ℕ :=
  let product := BinaryRational.mul (integral allowance) weight
  let checked := BinaryRational.le (integral count) product.1
  (checked.1, product.2 + checked.2 + 2)

theorem compare_value (count allowance : Bits) (weight : Fraction) :
    (compare count allowance weight).1 = true ↔
      (value count : ℚ≥0) ≤ (value allowance : ℚ≥0) * (decode weight).value := by
  simp only [compare, BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
    BinaryRational.mul_decode, RawNonnegativeRational.Code.value_mul, integral_value]

def budget (width : ℕ) : ℕ := 2048*(width+1)^2 + 2048*(2*width+2)^2 + 2

theorem compare_paid (count allowance : Bits) (weight : Fraction) {width : ℕ}
    (positive : 1 ≤ width) (countFits : count.length ≤ width) (allowanceFits : allowance.length ≤ width)
    (weightFits : StoredBounded weight width) : (compare count allowance weight).2 ≤ budget width := by
  have cw : StoredBounded (integral count) width := ⟨countFits, positive⟩
  have aw : StoredBounded (integral allowance) width := ⟨allowanceFits, positive⟩
  have product := BinaryRational.mul_charge aw weightFits
  have store := BinaryRational.mul_stored_bounded
    (BinaryFractionalRows.stored_raw_bound aw) (BinaryFractionalRows.stored_raw_bound weightFits)
  have store' : StoredBounded (BinaryRational.mul (integral allowance) weight).1 (2*width+1) := by
    simpa only [two_mul] using store
  have checked := BinaryRational.le_charge (BinaryFractionalWalkBounds.stored_mono cw (show width ≤ 2*width+1 by omega)) store'
  rw [show 2*width+1+1 = 2*width+2 by omega] at checked
  simp only [compare, budget]
  omega

end DirectedFlowCutGap.BinaryCorridorMarginalCheck
