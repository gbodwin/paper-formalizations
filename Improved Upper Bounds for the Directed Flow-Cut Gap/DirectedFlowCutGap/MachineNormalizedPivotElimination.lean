import DirectedFlowCutGap.MachinePivotElimination
import DirectedFlowCutGap.MachineNormalizedProjectionRows

/-! Run the addressed pivot solver with signed row operations that use
addressed rational normalization after the unreduced products and sums. -/
namespace DirectedFlowCutGap.MachineNormalizedPivotElimination

open MeasuredRationalRows (Row)
open MachineNormalizedProjectionRows (endpoint difference endpoint_words difference_words endpoint_bounds difference_bounds)

def arithmetic : MachinePivotElimination.Arithmetic where
  stepBudget := MachineNormalizedProjectionRows.stepBudget
  endpoint := endpoint
  difference := difference
  endpoint_value := fun r => by
    rw [endpoint_words,MeasuredRationalRows.endpoint_value]
    rfl
  difference_value := fun r s =>
    (congrArg Row.decode (difference_words r s)).trans (MeasuredRationalRows.sub_value r s)
  endpoint_bounds := endpoint_bounds
  difference_bounds := difference_bounds

abbrev infeasible := MachinePivotElimination.infeasibleWith arithmetic
abbrev budget := MachinePivotElimination.budgetWith arithmetic

theorem infeasible_value (n : ℕ) (rows : List (Row n)) :
    (infeasible n rows).1 = (MeasuredBinaryElimination.solve n rows).1.isNone :=
  MachinePivotElimination.infeasibleWith_value arithmetic n rows

theorem infeasible_paid (n : ℕ) {width : ℕ} (positive : 1 ≤ width)
    (rows : List (Row n)) (fits : ∀ r ∈ rows, r.Fits width) :
    (infeasible n rows).2 ≤ budget n rows.length width :=
  MachinePivotElimination.infeasibleWith_paid arithmetic n positive rows fits

end DirectedFlowCutGap.MachineNormalizedPivotElimination
