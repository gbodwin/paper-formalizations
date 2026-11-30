import DirectedFlowCutGap.AddressedCompactIntegerCutoff
import DirectedFlowCutGap.AddressedVertexRounding

/-! The compact cutoff through a uniform chain with closed adjacency, count and coordinate reads. -/
namespace DirectedFlowCutGap.AddressedClosedChainRounding

open Polynomial
open AddressedVertexRounding (Runner runWithBuilder runWithBuilder_observe resultWithBuilder_paid runWithBuilder_polynomial)
open BinaryUniformChainControl (materializeClosed materializeClosed_value materializeClosed_paid closedBudget closedBudget_mono closedBudget_eval)

def run : Runner := runWithBuilder materializeClosed AddressedCompactIntegerCutoff.runBinary

theorem run_observe : Runner.Sound run :=
  runWithBuilder_observe materializeClosed closedBudget materializeClosed_value materializeClosed_paid
    (fun _ _ le => closedBudget_mono le) AddressedCompactIntegerCutoff.runBinary AddressedCompactIntegerCutoff.binary_value

theorem result_paid : Runner.Accounted run :=
  resultWithBuilder_paid materializeClosed closedBudget materializeClosed_value materializeClosed_paid
    (fun _ _ le => closedBudget_mono le) AddressedCompactIntegerCutoff.runBinary
    (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)

theorem polynomial_bound : Runner.PolynomialWork run :=
  runWithBuilder_polynomial materializeClosed closedBudget materializeClosed_value materializeClosed_paid
    (fun _ _ le => closedBudget_mono le) (closedBudget X) (fun x => by rw [closedBudget_eval,eval_X])
    AddressedCompactIntegerCutoff.runBinary AddressedCompactIntegerCutoff.budget
    AddressedCompactIntegerCutoff.binary_paid AddressedCompactIntegerCutoff.budget_polynomial

end DirectedFlowCutGap.AddressedClosedChainRounding
