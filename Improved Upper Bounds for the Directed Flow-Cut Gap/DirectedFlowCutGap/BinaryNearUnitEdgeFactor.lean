import DirectedFlowCutGap.BinaryRational
import DirectedFlowCutGap.RationalNearUnitEdgeFactor

/-! Decide the near-unit exact-factor shortcut on literal binary operands.
The work bound uses stored widths, including padding in any field. -/
namespace DirectedFlowCutGap.BinaryNearUnitEdgeFactor

open BinaryArithmetic
open BinaryRational (Fraction decode)
open RationalNearUnitEdgeFactor (SmallSurplus)
open scoped NNReal NNRat

def run (vertices : Bits) (weight : Fraction) : Bool × ℕ :=
  let enough := lessEqual [false,false,true] vertices
  let above := BinaryArithmetic.compare weight.den weight.num
  let previous := predecessor vertices
  let scale := false :: previous.1
  let larger := increment true scale
  let left := mulCanonical scale weight.num
  let right := mulCanonical larger.1 weight.den
  let within := lessEqual left.1 right.1
  (enough.1 && above.less && within.1,
    enough.2 + above.steps + previous.2 + larger.2 + left.2 + right.2 + within.2 + 16)

private theorem within_iff (n : ℕ) (weight : Fraction) :
    ((n - 1 : ℕ) : ℚ≥0) * (decode weight).value ≤ ((n - 1 : ℕ) : ℚ≥0) + 1 / 2 ↔
      2 * (n - 1) * value weight.num ≤ (2 * (n - 1) + 1) * value weight.den := by
  let x : ℚ≥0 := ((n - 1 : ℕ) : ℚ≥0)
  let a : ℚ≥0 := (value weight.num : ℚ≥0)
  let b : ℚ≥0 := (value weight.den : ℚ≥0)
  change x * (a / b) ≤ x + 1 / 2 ↔ _
  have positive : 0 < b := Nat.cast_pos.mpr weight.den_pos
  have twoPositive : (0 : ℚ≥0) < 2 := by norm_num
  have left : 2 * (x * (a / b)) = (2 * x * a) / b := by
    rw [← mul_div_assoc,← mul_div_assoc,mul_assoc]
  have right : 2 * (x + 1 / 2) = 2 * x + 1 := by ring
  rw [← mul_le_mul_iff_of_pos_left twoPositive,left,right,div_le_iff₀ positive]
  change (2 : ℚ≥0) * ((n - 1 : ℕ) : ℚ≥0) * (value weight.num : ℚ≥0) ≤
    (2 * ((n - 1 : ℕ) : ℚ≥0) + 1) * (value weight.den : ℚ≥0) ↔ _
  norm_cast

theorem run_accepts (vertices : Bits) (weight : Fraction) :
    (run vertices weight).1 = true ↔ SmallSurplus (value vertices) (decode weight).value := by
  let scale := false :: (predecessor vertices).1
  let larger := increment true scale
  have scaleValue : value scale = 2 * (value vertices - 1) := by
    simp only [scale,value,Bool.toNat_false,zero_add,(predecessor_spec vertices).1]
  have largerValue : value larger.1 = 2 * (value vertices - 1) + 1 := by
    rw [(increment_spec true scale).1,scaleValue,Bool.toNat_true]
  have left := (canonical_values scale weight.num).2.1
  have right := (canonical_values larger.1 weight.den).2.1
  have four : value [false,false,true] = 4 := by decide
  have above : 1 < (decode weight).value ↔ value weight.den < value weight.num := by
    change (1 : ℚ≥0) < (value weight.num : ℚ≥0) / (value weight.den : ℚ≥0) ↔ _
    rw [lt_div_iff₀ (Nat.cast_pos.mpr weight.den_pos),one_mul]
    norm_cast
  change ((lessEqual [false,false,true] vertices).1 &&
      (BinaryArithmetic.compare weight.den weight.num).less &&
      (lessEqual (mulCanonical scale weight.num).1 (mulCanonical larger.1 weight.den).1).1) = true ↔
    4 ≤ value vertices ∧ 1 < (decode weight).value ∧ _
  simp only [Bool.and_eq_true,(lessEqual_spec _ _).1,(compare_spec _ _).1,
    four,left,right,scaleValue,largerValue,above,within_iff]
  tauto

def budget {R : Type*} [Semiring R] (width : R) : R :=
  1024 * (width + 3)^2 + 160 * (width + 3)

theorem run_paid (vertices : Bits) (weight : Fraction) {width : ℕ}
    (size : vertices.length ≤ width) (stored : BinaryRational.StoredBounded weight width) :
    (run vertices weight).2 ≤ budget width := by
  let previous := predecessor vertices
  let scale := false :: previous.1
  let larger := increment true scale
  let left := mulCanonical scale weight.num
  let right := mulCanonical larger.1 weight.den
  have previousWidth : previous.1.length ≤ width := by
    rw [(predecessor_spec vertices).2.1]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt vertices)).trans size)
  have scaleWidth : scale.length ≤ width + 1 := by
    simpa only [scale,List.length_cons] using Nat.succ_le_succ previousWidth
  have largerWidth : larger.1.length ≤ width + 2 :=
    (increment_spec true scale).2.1.trans (by omega)
  have leftFee := (canonical_charges (show scale.length ≤ width + 2 by omega)
    (show weight.num.length ≤ width + 2 from stored.1.trans (by omega))).2
  have rightFee := (canonical_charges largerWidth
    (show weight.den.length ≤ width + 2 from stored.2.trans (by omega))).2
  have leftWidth : left.1.length ≤ 3 * width + 5 := by
    change (trim (mul scale weight.num).1).1.length ≤ _
    have output := (mul_spec scale weight.num).2.1
    have length := (trim_spec (mul scale weight.num).1).2.2.1
    have input := stored.1
    omega
  have rightWidth : right.1.length ≤ 3 * width + 5 := by
    change (trim (mul larger.1 weight.den).1).1.length ≤ _
    have output := (mul_spec larger.1 weight.den).2.1
    have length := (trim_spec (mul larger.1 weight.den).1).2.2.1
    have input := stored.2
    omega
  have enoughFee := (lessEqual_spec [false,false,true] vertices).2
  simp only [List.length_cons,List.length_nil] at enoughFee
  have enoughWidth : max 3 vertices.length ≤ width + 3 := max_le (by omega) (by omega)
  have aboveFee := (compare_spec weight.den weight.num).2.2
  have aboveWidth : max weight.den.length weight.num.length ≤ width := max_le stored.2 stored.1
  have previousFee := (predecessor_spec vertices).2.2
  have largerFee := (increment_spec true scale).2.2
  have withinFee := (lessEqual_spec left.1 right.1).2
  have withinWidth := max_le leftWidth rightWidth
  change (lessEqual [false,false,true] vertices).2 + (BinaryArithmetic.compare weight.den weight.num).steps +
    previous.2 + larger.2 + left.2 + right.2 + (lessEqual left.1 right.1).2 + 16 ≤ budget width
  unfold budget
  change left.2 ≤ 512 * (width + 3)^2 at leftFee
  change right.2 ≤ 512 * (width + 3)^2 at rightFee
  change previous.2 ≤ _ at previousFee
  change larger.2 ≤ _ at largerFee
  omega

theorem factor_of_accepted (vertices : Bits) (weight : Fraction)
    (accepted : (run vertices weight).1 = true) :
    ExactFlowCutGap.efg (value vertices) ((decode weight).value : ℝ≥0) = 2 :=
  RationalNearUnitEdgeFactor.exact_of_smallSurplus ((run_accepts vertices weight).mp accepted)

/-- A measured exact answer on the supported interval. The empty result
allows callers to use their existing evaluator outside the interval. -/
def evaluate (vertices : Bits) (weight : Fraction) : Option ℕ × ℕ :=
  let tested := run vertices weight
  (if tested.1 then some 2 else none,tested.2 + 4)

theorem evaluate_spec (vertices : Bits) (weight : Fraction) :
    (evaluate vertices weight).1 =
      if SmallSurplus (value vertices) (decode weight).value then
        some (ExactFlowCutGap.efg (value vertices) ((decode weight).value : ℝ≥0))
      else none := by
  unfold evaluate
  dsimp only
  split
  · rename_i accepted
    rw [ite_eq_left ((run_accepts _ _).mp accepted),factor_of_accepted _ _ accepted]
  · rename_i rejected
    rw [ite_eq_right fun inside => rejected ((run_accepts _ _).mpr inside)]

theorem evaluate_paid (vertices : Bits) (weight : Fraction) {width : ℕ}
    (size : vertices.length ≤ width) (stored : BinaryRational.StoredBounded weight width) :
    (evaluate vertices weight).2 ≤ budget width + 4 :=
  Nat.add_le_add_right (run_paid vertices weight size stored) 4

end DirectedFlowCutGap.BinaryNearUnitEdgeFactor
