import DirectedFlowCutGap.BinarySurplusExcess
import DirectedFlowCutGap.BinarySurplusGuard

/-! Measure construction of the common integer factor and comparison
of a reached excess sum with the exact scaled surplus allowance. -/
namespace DirectedFlowCutGap.BinaryExcessGuard

open scoped NNRat
open BinaryArithmetic
open BinaryRational (Fraction StoredBounded decode)

def factorBits (vertices : Bits) : Bits × Nat :=
  let incremented := add false vertices [true]
  (false :: incremented.1, incremented.2 + 2)

theorem factorBits_spec (vertices : Bits) {B : Nat} (one : 1 ≤ B) (fit : vertices.length ≤ B) :
    value (factorBits vertices).1 = 2 * value vertices + 2 ∧
      (factorBits vertices).1.length ≤ B + 2 ∧
      (factorBits vertices).2 ≤ 16 * (B + 1) + 2 := by
  have bounds := add_spec false vertices [true]
  have widths : max vertices.length 1 ≤ B := max_le fit one
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at bounds
  simp only [factorBits, value, Bool.toNat_false, zero_add, List.length_cons]
  have numeric : value (add false vertices [true]).1 = value vertices + 1 := by
    exact bounds.1
  omega

private def integer (digits : Bits) : Fraction := ⟨digits, [true], by decide⟩
private def quarters : Fraction := ⟨[true,true], [false,false,true], by decide⟩

private theorem integer_value (digits : Bits) :
    (decode (integer digits)).value = (value digits : ℚ≥0) := by
  change (value digits : ℚ≥0) / 1 = _
  exact div_one _

private theorem quarters_value : (decode quarters).value = (3/4 : ℚ≥0) := by rfl

def finish (vertices support factor : Bits) (weight excess : Fraction) : Bool × Nat :=
  let enough := lessEqual [false,false,true] vertices
  let above := BinaryArithmetic.compare weight.den weight.num
  let pred := predecessor vertices
  let off := BinaryDivision.sub pred.1 support
  let bound := BinaryRational.add (integer off.1) excess
  let cap := BinaryRational.mul (integer factor) quarters
  let within := BinaryRational.le bound.1 cap.1
  (enough.1 && above.less && within.1,
    enough.2 + above.steps + pred.2 + off.2 + bound.2 + cap.2 + within.2 + 18)

theorem finish_accepts (vertices support factor : Bits) (weight excess : Fraction) :
    (finish vertices support factor weight excess).1 = true ↔
      4 ≤ value vertices ∧ 1 < (decode weight).value ∧
        ((value vertices - 1 - value support : Nat) : ℚ≥0) + (decode excess).value ≤
          (value factor : ℚ≥0) * (3/4) := by
  have four : value [false,false,true] = 4 := by decide
  have above : 1 < (decode weight).value ↔ value weight.den < value weight.num := by
    change (1 : ℚ≥0) < (value weight.num : ℚ≥0) / (value weight.den : ℚ≥0) ↔ _
    rw [lt_div_iff₀ (Nat.cast_pos.mpr weight.den_pos), one_mul]
    norm_cast
  simp only [finish, Bool.and_eq_true, and_assoc, (lessEqual_spec _ _).1, four,
    (compare_spec _ _).1, ← above, BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
    BinaryRational.add_decode, RawNonnegativeRational.Code.value_add, integer_value,
    (predecessor_spec vertices).1, (BinaryDivision.sub_spec _ _).1, BinaryRational.mul_decode,
    RawNonnegativeRational.Code.value_mul, quarters_value]

def budget (B : Nat) : Nat :=
  17*(B+1) + 16*(B+1) + 32*(B+1) + 64*(2*B+1) +
    4096*(B+1)^2 + 2048*(2*B+2+1)^2 + 18

theorem finish_paid (vertices support factor : Bits) (weight excess : Fraction) {B : Nat}
    (three : 3 ≤ B) (dimension : vertices.length ≤ B) (count : support.length ≤ B)
    (scale : factor.length ≤ B) (total : StoredBounded weight B) (sum : StoredBounded excess B) :
    (finish vertices support factor weight excess).2 ≤ budget B := by
  let pred := predecessor vertices
  let off := BinaryDivision.sub pred.1 support
  have predFit : pred.1.length ≤ B := by
    rw [(predecessor_spec vertices).2.1]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt vertices)).trans dimension)
  have offFit : off.1.length ≤ B := by
    rw [(BinaryDivision.sub_spec pred.1 support).2.1]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt pred.1)).trans predFit)
  have left : StoredBounded (integer off.1) B := ⟨offFit, by change 1 ≤ B; omega⟩
  have multiplier : StoredBounded (integer factor) B := ⟨scale, by change 1 ≤ B; omega⟩
  have fixed : StoredBounded quarters B := ⟨by simp [quarters]; omega, by simpa [quarters] using three⟩
  let bound := BinaryRational.add (integer off.1) excess
  let cap := BinaryRational.mul (integer factor) quarters
  have boundFit : StoredBounded bound.1 (2*B+2) := by
    rw [two_mul]
    exact BinaryRational.add_stored_bounded (BinaryFractionalRows.stored_raw_bound left)
      (BinaryFractionalRows.stored_raw_bound sum)
  have capFit : StoredBounded cap.1 (2*B+2) := by
    apply BinaryFractionalWalkBounds.stored_mono (A := 2*B+1)
    · rw [two_mul]
      exact BinaryRational.mul_stored_bounded (BinaryFractionalRows.stored_raw_bound multiplier)
        (BinaryFractionalRows.stored_raw_bound fixed)
    · omega
  have enoughFee := (lessEqual_spec [false,false,true] vertices).2
  have enoughFit : max [false,false,true].length vertices.length ≤ B := max_le (by simpa using three) dimension
  have aboveFee := (compare_spec weight.den weight.num).2.2
  have aboveFit : max weight.den.length weight.num.length ≤ B := max_le total.2 total.1
  have walked := (predecessor_spec vertices).2.2
  have removed := (BinaryDivision.sub_spec pred.1 support).2.2
  have sumFee := BinaryRational.add_charge left sum
  have capFee := BinaryRational.mul_charge multiplier fixed
  have tested := BinaryRational.le_charge boundFit capFit
  change bound.2 ≤ _ at sumFee
  change cap.2 ≤ _ at capFee
  change (lessEqual [false,false,true] vertices).2 + (BinaryArithmetic.compare weight.den weight.num).steps +
    pred.2 + off.2 + bound.2 + cap.2 + (BinaryRational.le bound.1 cap.1).2 + 18 ≤ _
  change pred.2 ≤ _ at walked
  change off.2 ≤ _ at removed
  unfold budget
  omega

end DirectedFlowCutGap.BinaryExcessGuard
