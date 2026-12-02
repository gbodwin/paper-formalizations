import DirectedFlowCutGap.NormalizedSurplusQuota
import DirectedFlowCutGap.BinaryNearUnitEdgeFactor

/-! Test the mandatory-arc surplus guard on the stored binary operands. -/
namespace DirectedFlowCutGap.BinarySurplusGuard

open BinaryArithmetic
open BinaryRational (Fraction decode)
open NormalizedSurplusQuota (Band)
open scoped NNRat

def run (vertices support : Bits) (weight : Fraction) : Bool × Nat :=
  let enough := lessEqual [false, false, true] vertices
  let above := BinaryArithmetic.compare weight.den weight.num
  let pred := predecessor vertices
  let off := BinaryDivision.sub pred.1 support
  let scale := false :: false :: off.1
  let larger := add false scale [true, true]
  let left := mulCanonical scale weight.num
  let right := mulCanonical larger.1 weight.den
  let fits := lessEqual left.1 right.1
  (enough.1 && above.less && fits.1,
    enough.2 + above.steps + pred.2 + off.2 + larger.2 + left.2 + right.2 + fits.2 + 20)

private theorem inequality (k : Nat) (weight : Fraction) (lower : 1 ≤ (decode weight).value) :
    (k : ℚ≥0) * ((decode weight).value - 1) ≤ 3/4 ↔
      4 * k * value weight.num ≤ (4 * k + 3) * value weight.den := by
  let x : ℚ≥0 := k
  let W := (decode weight).value
  have shift : x * (W - 1) + x = x * W := by
    calc
      _ = x * ((W - 1) + 1) := by rw [mul_add, mul_one]
      _ = _ := congrArg (fun y => x * y) (tsub_add_cancel_of_le lower)
  have equivalent : x * (W - 1) ≤ 3/4 ↔ x * W ≤ x + 3/4 := by
    rw [← shift, add_comm x, add_le_add_iff_right]
  change x * (W - 1) ≤ 3/4 ↔ _
  rw [equivalent]
  let num := (value weight.num : ℚ≥0)
  let den := (value weight.den : ℚ≥0)
  have positive : 0 < den := Nat.cast_pos.mpr weight.den_pos
  change x * (num / den) ≤ x + 3/4 ↔ _
  have left : 4 * (x * (num / den)) = (4 * x * num) / den := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_assoc]
  have right : 4 * (x + 3/4) = 4 * x + 3 := by ring
  rw [← mul_le_mul_iff_of_pos_left (show (0 : ℚ≥0) < 4 by norm_num), left, right, div_le_iff₀ positive]
  change (4 : ℚ≥0) * (k : ℚ≥0) * (value weight.num : ℚ≥0) ≤
    (4 * (k : ℚ≥0) + 3) * (value weight.den : ℚ≥0) ↔ _
  norm_cast

theorem run_accepts (vertices support : Bits) (weight : Fraction) :
    (run vertices support weight).1 = true ↔
      Band (value vertices) (decode weight).value (value support) := by
  let off := (BinaryDivision.sub (predecessor vertices).1 support).1
  let scale := false :: false :: off
  let larger := add false scale [true, true]
  let n := value vertices
  let k := n - 1 - value support
  have offValue : value off = k := by
    simp only [off, k, n, (BinaryDivision.sub_spec _ _).1, (predecessor_spec vertices).1]
  have scaleValue : value scale = 4 * k := by
    simp only [scale, value, Bool.toNat_false, zero_add, offValue]
    omega
  have largerValue : value larger.1 = 4 * k + 3 := by
    have three : value [true, true] = 3 := by decide
    rw [(add_spec false scale [true, true]).1, scaleValue, three, Bool.toNat_false, add_zero]
  have four : value [false, false, true] = 4 := by decide
  have above : 1 < (decode weight).value ↔ value weight.den < value weight.num := by
    change (1 : ℚ≥0) < (value weight.num : ℚ≥0) / (value weight.den : ℚ≥0) ↔ _
    rw [lt_div_iff₀ (Nat.cast_pos.mpr weight.den_pos), one_mul]
    norm_cast
  change ((lessEqual [false, false, true] vertices).1 &&
    (BinaryArithmetic.compare weight.den weight.num).less &&
    (lessEqual (mulCanonical scale weight.num).1 (mulCanonical larger.1 weight.den).1).1) = true ↔
    4 ≤ n ∧ 1 < (decode weight).value ∧ (k : ℚ≥0) * ((decode weight).value - 1) ≤ 3/4
  simp only [Bool.and_eq_true, and_assoc, (lessEqual_spec _ _).1, four,
    (compare_spec _ _).1, ← above, (canonical_values scale weight.num).2.1,
    (canonical_values larger.1 weight.den).2.1, scaleValue, largerValue]
  constructor
  · rintro ⟨enough, larger, fits⟩
    exact ⟨enough, larger, (inequality k weight larger.le).mpr fits⟩
  · rintro ⟨enough, larger, fits⟩
    exact ⟨enough, larger, (inequality k weight larger.le).mp fits⟩

def budget (width : Nat) : Nat := 1024 * (width + 4)^2 + 512 * (width + 4)

theorem run_paid (vertices support : Bits) (weight : Fraction) {width : Nat}
    (verticesFit : vertices.length ≤ width) (supportFit : support.length ≤ width)
    (weightFit : BinaryRational.StoredBounded weight width) : (run vertices support weight).2 ≤ budget width := by
  let pred := predecessor vertices
  let off := BinaryDivision.sub pred.1 support
  let scale := false :: false :: off.1
  let larger := add false scale [true, true]
  let left := mulCanonical scale weight.num
  let right := mulCanonical larger.1 weight.den
  have predFit : pred.1.length ≤ width := by
    rw [(predecessor_spec vertices).2.1]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt vertices)).trans verticesFit)
  have offFit : off.1.length ≤ width := by
    rw [(BinaryDivision.sub_spec pred.1 support).2.1]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt pred.1)).trans predFit)
  have scaleFit : scale.length ≤ width + 2 := by
    simp only [scale, List.length_cons]
    omega
  have largerFit : larger.1.length ≤ width + 3 := by
    apply (add_spec false scale [true, true]).2.1.trans
    simp only [List.length_cons, List.length_nil]
    have bound : max scale.length 2 ≤ width + 2 := max_le scaleFit (by omega)
    omega
  have leftFee := (canonical_charges (scaleFit.trans (Nat.le_succ _)) (weightFit.1.trans (by omega : width ≤ width+3))).2
  have rightFee := (canonical_charges largerFit (weightFit.2.trans (by omega : width ≤ width+3))).2
  have leftWidth : left.1.length ≤ 3 * width + 7 := by
    change (trim (mul scale weight.num).1).1.length ≤ _
    have output := (mul_spec scale weight.num).2.1
    have length := (trim_spec (mul scale weight.num).1).2.2.1
    have width := weightFit.1
    omega
  have rightWidth : right.1.length ≤ 3 * width + 7 := by
    change (trim (mul larger.1 weight.den).1).1.length ≤ _
    have output := (mul_spec larger.1 weight.den).2.1
    have length := (trim_spec (mul larger.1 weight.den).1).2.2.1
    have width := weightFit.2
    omega
  have enoughFee := (lessEqual_spec [false,false,true] vertices).2
  have enoughWidth : max 3 vertices.length ≤ width + 3 := max_le (by omega) (by omega)
  have aboveFee := (compare_spec weight.den weight.num).2.2
  have aboveWidth : max weight.den.length weight.num.length ≤ width := max_le weightFit.2 weightFit.1
  have predFee := (predecessor_spec vertices).2.2
  have offFee := (BinaryDivision.sub_spec pred.1 support).2.2
  have largerFee := (add_spec false scale [true, true]).2.2
  have largerWidth : max scale.length [true, true].length ≤ width + 2 := max_le scaleFit (by simp)
  have withinFee := (lessEqual_spec left.1 right.1).2
  have withinWidth := max_le leftWidth rightWidth
  change (lessEqual [false,false,true] vertices).2 + (BinaryArithmetic.compare weight.den weight.num).steps +
    pred.2 + off.2 + larger.2 + left.2 + right.2 + (lessEqual left.1 right.1).2 + 20 ≤ budget width
  unfold budget
  change left.2 ≤ 512 * (width + 4)^2 at leftFee
  change right.2 ≤ 512 * (width + 4)^2 at rightFee
  change pred.2 ≤ _ at predFee
  change off.2 ≤ _ at offFee
  change larger.2 ≤ _ at largerFee
  simp only [List.length_cons, List.length_nil] at enoughFee
  omega

end DirectedFlowCutGap.BinarySurplusGuard
