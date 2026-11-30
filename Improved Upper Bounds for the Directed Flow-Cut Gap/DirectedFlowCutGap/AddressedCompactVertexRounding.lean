import DirectedFlowCutGap.AddressedCompactIntegerCutoff
import DirectedFlowCutGap.AddressedVertexRounding

/-! The compact hard cutoff through the measured mass and size reductions. -/
namespace DirectedFlowCutGap.AddressedCompactVertexRounding

open AddressedVertexRounding (Runner runWith runWith_observe resultWith_paid runWith_polynomial)

def run : Runner := runWith AddressedCompactIntegerCutoff.runBinary

theorem run_observe : Runner.Sound run :=
  runWith_observe AddressedCompactIntegerCutoff.runBinary AddressedCompactIntegerCutoff.binary_value

theorem result_paid : Runner.Accounted run :=
  resultWith_paid AddressedCompactIntegerCutoff.runBinary
    (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)

theorem polynomial_bound : Runner.PolynomialWork run :=
  runWith_polynomial AddressedCompactIntegerCutoff.runBinary AddressedCompactIntegerCutoff.budget
    AddressedCompactIntegerCutoff.binary_paid AddressedCompactIntegerCutoff.budget_polynomial

end DirectedFlowCutGap.AddressedCompactVertexRounding
