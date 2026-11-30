import DirectedFlowCutGap.AddressedIntegerCutoff
import DirectedFlowCutGap.PaidVertexRoundingCost

/-! Run the uniform, weighted, and size reductions with the addressed
cutoff, preserving the returned mask and literal unread tape. -/
namespace DirectedFlowCutGap.AddressedVertexRounding

open BinaryArithmetic EncodedUnitCostReplication Polynomial
open PhysicalCoverAccess (Read)
open PhysicalIntegerRounding (Result)

def run {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) : Read (Result n) :=
  PaidVertexRounding.runnerUsing AddressedIntegerCutoff.runBinary mode T D tape

theorem run_observe {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    (run mode T D tape).1.map Result.observe = (PaidVertexRounding.runner mode T D tape).1.map Result.observe :=
  PaidVertexRounding.runnerUsing_observe AddressedIntegerCutoff.runBinary GuardedCutoffWork.runBinary
    AddressedIntegerCutoff.binary_value mode T D tape

theorem result_paid {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    {out : Result n} (reached : (run mode T D tape).1=some out) : out.paid ≤ (run mode T D tape).2 :=
  PaidVertexRounding.runnerUsing_result_paid AddressedIntegerCutoff.runBinary
    (fun T adj L bits _ seen => AddressedIntegerCutoff.result_paid T adj L bits seen)
    mode T D tape reached

theorem polynomial_bound : ∃ q : Polynomial ℕ, ∀ {n b T y : ℕ},
    n ≤ y → T ≤ y → b ≤ y+1+PhysicalSourceDispatch.instructionPolynomial.eval y →
    ∀ (mode : ChargedVertexModes.Mode) (D : Input n), VertexReductionWidths.InputFits D b → ∀ tape,
      (run mode T D tape).2 ≤ q.eval y :=
  PaidVertexRounding.polynomial_bound_using AddressedIntegerCutoff.runBinary AddressedIntegerCutoff.budget
    AddressedIntegerCutoff.binary_paid AddressedIntegerCutoff.budget_polynomial

end DirectedFlowCutGap.AddressedVertexRounding
