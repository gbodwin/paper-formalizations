import DirectedFlowCutGap.SurplusExcessWire
import DirectedFlowCutGap.BinaryRationalBudget
import DirectedFlowCutGap.BinaryFractionalRows

/-! Clear the common ceiling denominator before measuring each
saturated excess. The same integer multiplier serves all arc fields. -/
namespace DirectedFlowCutGap.BinarySurplusExcess

open scoped NNRat BigOperators
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal originalWeight)
open RationalNearUnitEdgeFamily (mandatory)

private def integer (digits : Bits) : Fraction :=
  ⟨digits, [true], by decide⟩

private theorem integer_value (digits : Bits) :
    (decode (integer digits)).value = (value digits : ℚ≥0) := by
  change (value digits : ℚ≥0) / 1 = _
  exact div_one _

def scaledCell (factor : Bits) (weight : Fraction) : Fraction × Nat :=
  let scaled := BinaryRational.mul (integer factor) weight
  let excess := BinaryRational.subtractNat scaled.1 [true]
  (excess.1, scaled.2 + excess.2 + 4)

def cellBudget (B : Nat) : Nat :=
  2048 * (B + 1)^2 + 512 * (2*B+1+1)^2 + 64 * (4*(2*B+1)+2) + 9

theorem scaledCell_spec (factor : Bits) (weight : Fraction) {B : Nat}
    (one : 1 ≤ B) (width : factor.length ≤ B) (fits : StoredBounded weight B) :
    (decode (scaledCell factor weight).1).value =
        (value factor : ℚ≥0) * (decode weight).value - 1 ∧
      StoredBounded (scaledCell factor weight).1 (2*B+1) ∧
      (scaledCell factor weight).2 ≤ cellBudget B := by
  let scaled := BinaryRational.mul (integer factor) weight
  have fitsFactor : StoredBounded (integer factor) B := ⟨width,one⟩
  have fitsScaled : StoredBounded scaled.1 (2*B+1) := by
    rw [two_mul]
    exact BinaryRational.mul_stored_bounded (BinaryFractionalRows.stored_raw_bound fitsFactor)
      (BinaryFractionalRows.stored_raw_bound fits)
  have valueScaled : (decode scaled.1).value = (value factor : ℚ≥0) * (decode weight).value := by
    unfold scaled
    rw [BinaryRational.mul_decode, RawNonnegativeRational.Code.value_mul, integer_value]
  have multiplied := BinaryRational.mul_charge fitsFactor fits
  have subtracted := BinaryRational.subtractNat_paid scaled.1 [true] fitsScaled
    (show [true].length ≤ 2*B+1 by simp)
  refine ⟨?_, BinaryRational.subtractNat_stored scaled.1 [true] fitsScaled, ?_⟩
  · change (decode (BinaryRational.subtractNat scaled.1 [true]).1).value = _
    rw [BinaryRational.subtractNat_value, valueScaled]
    rfl
  · change scaled.2 + (BinaryRational.subtractNat scaled.1 [true]).2 + 4 ≤ cellBudget B
    change scaled.2 ≤ _ at multiplied
    unfold cellBudget
    omega

def factor (n : Nat) : ℚ≥0 := 2 * (n : ℚ≥0) + 2

theorem factor_pos (n : Nat) : 0 < factor n := by unfold factor; positivity

def scaledBound {n : Nat} (A : Adjacency n) (w : Weights n) : ℚ≥0 :=
  ((n - 1 - (mandatory A w).card : Nat) : ℚ≥0) +
    ∑ e ∈ Finset.univ \ mandatory A w, (factor n * originalWeight A w e - 1)

theorem scaledBound_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    scaledBound A w = factor n *
      (((n - 1 - (mandatory A w).card : Nat) : ℚ≥0) * SurplusExcessWire.ceiling n +
        SurplusExcess.excess A w (SurplusExcessWire.ceiling n)) := by
  have cancellation : factor n * SurplusExcessWire.ceiling n = 1 := by
    change factor n * (1 / factor n) = 1
    rw [mul_one_div, div_self (factor_pos n).ne']
  unfold scaledBound SurplusExcess.excess
  rw [mul_add, Finset.mul_sum]
  rw [mul_left_comm (factor n), cancellation, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_tsub, cancellation]

theorem scaledBound_iff {n : Nat} (A : Adjacency n) (w : Weights n) :
    SurplusExcess.admitted A w (SurplusExcessWire.ceiling n) ↔
      4 ≤ n ∧ 1 < originalTotal A w ∧ scaledBound A w ≤ factor n * (3/4) := by
  unfold SurplusExcess.admitted
  rw [scaledBound_value, mul_le_mul_iff_right₀ (factor_pos n)]

end DirectedFlowCutGap.BinarySurplusExcess
