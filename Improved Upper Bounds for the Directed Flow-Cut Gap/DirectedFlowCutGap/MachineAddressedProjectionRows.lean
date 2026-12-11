import DirectedFlowCutGap.MachineCanonicalRationalArithmetic
import DirectedFlowCutGap.MachineSignedWordArithmetic
import DirectedFlowCutGap.MachineNormalizedProjectionRows
import DirectedFlowCutGap.MachinePivotElimination

/-! Use addressed word calls for the raw products, signed sums, reciprocal
cross-products, and normalization of stored projection fields. -/
namespace DirectedFlowCutGap.MachineAddressedProjectionRows

open BinaryArithmetic (Bits)
open MeasuredRationalRows (Row)
open MachineNormalizedProjectionRows (RawArithmetic endpointUsing differenceUsing endpointUsing_words
  differenceUsing_words endpointUsing_bounds differenceUsing_bounds stepBudgetUsing)

def raw : RawArithmetic where
  product := MachineCanonicalWordArithmetic.product
  signedSum := MachineSignedWordArithmetic.add
  quotient := MachineCanonicalRationalArithmetic.div
  productBudget := fun width => MachineCanonicalWordArithmetic.productBudget (2*width)
  sumBudget := fun width => MachineSignedWordArithmetic.addBudget (2*width)
  quotientBudget := MachineCanonicalRationalArithmetic.divBudget
  product_words := fun a b => (MachineCanonicalWordArithmetic.product_spec a b).1
  sum_words := MachineSignedWordArithmetic.add_words
  quotient_words := MachineCanonicalRationalArithmetic.div_words
  product_paid := fun {a b} {width} aFit bFit =>
    (MachineCanonicalWordArithmetic.product_spec a b).2.trans
      (MachineCanonicalWordArithmetic.productBudget_mono (by omega : a.length+b.length ≤ 2*width))
  sum_paid := fun {a b} {width} aFit bFit =>
    MachineSignedWordArithmetic.add_paid a b (by omega : a.magnitude.length+b.magnitude.length ≤ 2*width)
  quotient_paid := MachineCanonicalRationalArithmetic.div_paid

def arithmetic : MachinePivotElimination.Arithmetic where
  stepBudget := stepBudgetUsing raw
  endpoint := endpointUsing raw
  difference := differenceUsing raw
  endpoint_value := fun r => by
    rw [endpointUsing_words,MeasuredRationalRows.endpoint_value]
    rfl
  difference_value := fun r s =>
    (congrArg Row.decode (differenceUsing_words raw r s)).trans (MeasuredRationalRows.sub_value r s)
  endpoint_bounds := endpointUsing_bounds raw
  difference_bounds := differenceUsing_bounds raw

abbrev infeasible := MachinePivotElimination.infeasibleWith arithmetic
abbrev budget := MachinePivotElimination.budgetWith arithmetic

theorem infeasible_value (n : ℕ) (rows : List (Row n)) :
    (infeasible n rows).1 = (MeasuredBinaryElimination.solve n rows).1.isNone :=
  MachinePivotElimination.infeasibleWith_value arithmetic n rows

theorem infeasible_paid (n : ℕ) {width : ℕ} (positive : 1 ≤ width)
    (rows : List (Row n)) (fits : ∀ r ∈ rows, r.Fits width) :
    (infeasible n rows).2 ≤ budget n rows.length width :=
  MachinePivotElimination.infeasibleWith_paid arithmetic n positive rows fits

end DirectedFlowCutGap.MachineAddressedProjectionRows
