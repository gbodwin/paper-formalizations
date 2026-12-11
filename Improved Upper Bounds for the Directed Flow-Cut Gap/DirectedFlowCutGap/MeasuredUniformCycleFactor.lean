import DirectedFlowCutGap.UniformRationalCycleFactor
import DirectedFlowCutGap.BinaryDivision

/-! Compute the scalar cycle factor directly on padded binary words. The
charge counts reached operations in the existing binary arithmetic ledger. -/
namespace DirectedFlowCutGap.MeasuredUniformCycleFactor

open BinaryArithmetic (Bits value predecessor add lessEqual mul)
open UniformRationalCycleFactor (threshold exactFactor)

private def nextQuotient (numerator divisor : Bits) : Bits × ℕ :=
  let previous := predecessor numerator
  let divided := BinaryDivision.divide previous.1 divisor
  let incremented := add true divided.quotient []
  (incremented.1,previous.2+divided.steps+incremented.2+6)

private theorem nextQuotient_value (numerator divisor : Bits) :
    value (nextQuotient numerator divisor).1 = threshold (value divisor) (value numerator) := by
  simp only [nextQuotient,(BinaryArithmetic.add_spec true _ _).1,(BinaryDivision.divide_spec _ _).1,
    (BinaryArithmetic.predecessor_spec _).1,BinaryArithmetic.value,Bool.toNat_true,add_zero,threshold]

private theorem nextQuotient_width (numerator divisor : Bits) :
    (nextQuotient numerator divisor).1.length ≤ numerator.length+1 := by
  let previous := predecessor numerator
  let divided := BinaryDivision.divide previous.1 divisor
  have quotient : divided.quotient.length ≤ numerator.length := by
    rw [(BinaryDivision.divide_spec previous.1 divisor).2.2.1]
    apply Nat.size_le.mpr
    calc
      _ ≤ value previous.1 := Nat.div_le_self ..
      _ ≤ value numerator := by
        dsimp only [previous]
        rw [(BinaryArithmetic.predecessor_spec numerator).1]
        exact Nat.sub_le ..
      _ < _ := BinaryArithmetic.value_lt numerator
  have size := (BinaryArithmetic.add_spec true divided.quotient []).2.1
  simp only [List.length_nil,max_zero] at size
  exact size.trans (Nat.add_le_add_right quotient 1)

private theorem nextQuotient_paid {numerator divisor : Bits} {width : ℕ}
    (numFits : numerator.length ≤ width) (divisorFits : divisor.length ≤ width) :
    (nextQuotient numerator divisor).2 ≤ 1200*(width+1)^2 := by
  let previous := predecessor numerator
  let divided := BinaryDivision.divide previous.1 divisor
  have prevFits : previous.1.length ≤ numerator.length := by
    dsimp only [previous]
    rw [(BinaryArithmetic.predecessor_spec numerator).2.1]
    exact Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt (BinaryArithmetic.value_lt numerator))
  have quotientFits : divided.quotient.length ≤ numerator.length := by
    rw [(BinaryDivision.divide_spec previous.1 divisor).2.2.1]
    exact Nat.size_le.mpr ((Nat.div_le_self ..).trans_lt
      (Nat.lt_of_lt_of_le (BinaryArithmetic.value_lt previous.1) (Nat.pow_le_pow_right (by decide) prevFits)))
  have predFee := (BinaryArithmetic.predecessor_spec numerator).2.2
  have divFee := BinaryDivision.divide_charge_bound (prevFits.trans numFits) divisorFits
  have addFee := (BinaryArithmetic.add_spec true divided.quotient []).2.2
  simp only [List.length_nil,max_zero] at addFee
  change previous.2+divided.steps+(add true divided.quotient []).2+6 ≤ _
  nlinarith [Nat.zero_le (width^2)]

/-- Return the exact scalar result and the charge of the comparisons,
predecessors, divisions, and products that were reached. -/
def evaluate (vertices num den : Bits) : ℕ × ℕ :=
  let d := nextQuotient den num
  let active := BinaryArithmetic.compare d.1 vertices
  if active.less then
    let count := nextQuotient vertices d.1
    let copies := mul count.1 den
    let allowed := mul vertices num
    let fits := lessEqual copies.1 allowed.1
    (if fits.1 then 1 else 2,d.2+active.steps+count.2+copies.2+allowed.2+fits.2+10)
  else (0,d.2+active.steps+4)

theorem evaluate_value (vertices num den : Bits) :
    (evaluate vertices num den).1 = exactFactor (value vertices) (value num) (value den) := by
  unfold evaluate exactFactor
  dsimp only
  have compared := (BinaryArithmetic.compare_spec (nextQuotient den num).1 vertices).1
  rw [nextQuotient_value] at compared
  by_cases active : threshold (value num) (value den) < value vertices
  · rw [ite_eq_left (compared.mpr active),ite_eq_right (not_le_of_gt active)]
    dsimp only
    have fits := (BinaryArithmetic.lessEqual_spec
      (mul (nextQuotient vertices (nextQuotient den num).1).1 den).1 (mul vertices num).1).1
    rw [(BinaryArithmetic.mul_spec _ _).1,(BinaryArithmetic.mul_spec _ _).1,nextQuotient_value,nextQuotient_value] at fits
    change _ = (if threshold (threshold (value num) (value den)) (value vertices)*value den ≤ value vertices*value num
        then 1 else 2)
    by_cases enough : threshold (threshold (value num) (value den)) (value vertices)*value den ≤ value vertices*value num
    · rw [ite_eq_left (fits.mpr enough),ite_eq_left enough]
    · rw [ite_eq_right (fun claim => enough (fits.mp claim)),ite_eq_right enough]
  · rw [ite_eq_right (fun claim => active (compared.mp claim)),ite_eq_left (le_of_not_gt active)]

private theorem product_paid {left right : Bits} {width : ℕ}
    (leftFit : left.length ≤ width+1) (rightFit : right.length ≤ width+1) :
    (mul left right).2 ≤ 128*(width+2)^2 := by
  calc
    _ ≤ 64*(left.length+1)*(left.length+right.length+2) := (BinaryArithmetic.mul_spec left right).2.2
    _ ≤ 64*(width+2)*(2*(width+2)) := Nat.mul_le_mul (Nat.mul_le_mul_left 64 (by omega)) (by omega)
    _ = _ := by ring

private theorem active_bound (w : ℕ) :
    1200*(w+1)^2 + 16*(w+2) + 1200*(w+2)^2 + 128*(w+2)^2 + 128*(w+2)^2 + 17*(3*(w+2)+1) + 10 ≤
      4000*(w+2)^2 := by
  nlinarith [Nat.zero_le (w^2)]

private theorem inactive_bound (w : ℕ) : 1200*(w+1)^2+16*(w+2)+4 ≤ 4000*(w+2)^2 := by
  nlinarith [Nat.zero_le (w^2)]

theorem evaluate_paid {vertices num den : Bits} {width : ℕ}
    (verticesFit : vertices.length ≤ width) (numFit : num.length ≤ width) (denFit : den.length ≤ width) :
    (evaluate vertices num den).2 ≤ 4000*(width+2)^2 := by
  let d := nextQuotient den num
  let compareD := BinaryArithmetic.compare d.1 vertices
  have dFit : d.1.length ≤ width+1 := (nextQuotient_width den num).trans (by omega)
  have dPaid : d.2 ≤ 1200*(width+1)^2 := nextQuotient_paid denFit numFit
  have comparison : compareD.steps ≤ 16*(width+2) :=
    (BinaryArithmetic.compare_spec d.1 vertices).2.2.trans (by
      have h : max d.1.length vertices.length ≤ width+1 := max_le dFit (by omega)
      omega)
  change (if compareD.less then _ else (0,d.2+compareD.steps+4)).2 ≤ _
  split
  · dsimp only
    let count := nextQuotient vertices d.1
    have countFit : count.1.length ≤ width+1 := (nextQuotient_width vertices d.1).trans (by omega)
    have countPaid : count.2 ≤ 1200*(width+2)^2 := nextQuotient_paid (by omega) dFit
    let copies := mul count.1 den
    let allowed := mul vertices num
    have copiesFit : copies.1.length ≤ 3*(width+2) :=
      (BinaryArithmetic.mul_spec count.1 den).2.1.trans (by omega)
    have allowedFit : allowed.1.length ≤ 3*(width+2) :=
      (BinaryArithmetic.mul_spec vertices num).2.1.trans (by omega)
    have copiesPaid : copies.2 ≤ 128*(width+2)^2 := product_paid countFit (by omega)
    have allowedPaid : allowed.2 ≤ 128*(width+2)^2 :=
      product_paid (left:=vertices) (right:=num) (by omega) (by omega)
    have final : (lessEqual copies.1 allowed.1).2 ≤ 17*(3*(width+2)+1) :=
      (BinaryArithmetic.lessEqual_spec copies.1 allowed.1).2.trans (by
        have h := max_le copiesFit allowedFit
        omega)
    change d.2+compareD.steps+count.2+copies.2+allowed.2+(lessEqual copies.1 allowed.1).2+10 ≤ _
    exact le_trans (by omega) (active_bound width)
  · dsimp only
    exact le_trans (by omega) (inactive_bound width)

end DirectedFlowCutGap.MeasuredUniformCycleFactor
