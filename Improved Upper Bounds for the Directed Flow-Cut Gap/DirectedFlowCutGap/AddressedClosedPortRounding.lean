import DirectedFlowCutGap.AddressedClosedChainRounding

/-! The closed shortcut phase is used by both vertex rounding modes.
Only the preparation work changes at this boundary. -/
namespace DirectedFlowCutGap.AddressedClosedPortRounding

open Polynomial
open AddressedVertexRounding (Runner)
open BinaryUniformChainControl (materializeClosed materializeClosed_value materializeClosed_paid closedBudget)
open AddressedCompactIntegerCutoff (runBinary)

def run : Runner := PaidVertexRounding.runnerUsingClosed materializeClosed runBinary

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  have compared := PaidVertexRounding.runnerUsingClosed_refines materializeClosed runBinary mode T D tape
  exact compared.1.trans (AddressedClosedChainRounding.run_observe mode T D tape)

theorem result_paid : Runner.Accounted run :=
  PaidVertexRounding.runnerUsingClosed_accounted materializeClosed closedBudget materializeClosed_value
    materializeClosed_paid runBinary (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)

theorem polynomial_bound : Runner.PolynomialWork run := by
  obtain ⟨base,base_paid⟩ := AddressedClosedChainRounding.polynomial_bound
  refine ⟨base+ClosedShortcutMatrix.budget (3*X),?_⟩
  intro n b T y dimension trials width mode D fits tape
  have compared := PaidVertexRounding.runnerUsingClosed_refines materializeClosed runBinary mode T D tape
  have work := base_paid dimension trials width mode D fits tape
  have added := ClosedShortcutMatrix.budget_mono (Nat.mul_le_mul_left 3 dimension)
  rw [eval_add,ClosedShortcutMatrix.budget_eval,eval_mul,eval_ofNat,eval_X]
  exact compared.2.trans (Nat.add_le_add work added)

end DirectedFlowCutGap.AddressedClosedPortRounding
