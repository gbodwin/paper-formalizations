import DirectedFlowCutGap.CheckedFuelWords
import DirectedFlowCutGap.MeasuredBinaryValue

/-! Use the certified binary allowance as a natural fuel counter. The
representation change receives its own recorded charge. -/
namespace DirectedFlowCutGap.CheckedFuelNatural

open BinaryArithmetic Polynomial

def make (source : Bits) : Nat × Nat :=
  let word := CheckedFuelWords.make source
  let fuel := MeasuredBinaryValue.read word.1
  (fuel.1,word.2+fuel.2)

theorem make_value (source : Bits) :
    (make source).1 = (PhysicalSourceDispatch.instructionPolynomial+1).eval source.length := by
  unfold make
  rw [MeasuredBinaryValue.read_value]
  exact CheckedFuelWords.make_value source

noncomputable def budget : Polynomial Nat :=
  C (12+CheckedFuelWords.workFactor)*(X+1)^2+
    MeasuredBinaryValue.budget (C CheckedFuelWords.widthFactor*(X+1))

theorem make_work (source : Bits) : (make source).2 ≤ budget.eval source.length := by
  have evaluated := CheckedFuelWords.make_work source
  have width := CheckedFuelWords.make_width source
  have decoded := (MeasuredBinaryValue.read_work (CheckedFuelWords.make source).1).trans
    (MeasuredBinaryValue.budget_mono width)
  unfold budget
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one,MeasuredBinaryValue.budget_eval]
  rw [← CheckedFuelWords.budget_factor]
  exact Nat.add_le_add evaluated decoded

end DirectedFlowCutGap.CheckedFuelNatural
