import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap
open scoped NNRat

private def checkEndpoints : IO Unit := do
  let rows : List (RationalFourierMotzkin.Row 1) := [⟨fun _ => 1,-(1/3)⟩,⟨fun _ => -1,2/3⟩]
  let values := (RationalFacetCandidates.candidates rows).map fun q => q 0
  unless values.contains (1/3) && values.contains (2/3) &&
    values.all (fun x => decide (1/3 ≤ x ∧ x ≤ 2/3)) do
    throw (IO.userError "the exhaustive rational endpoints missed a bound")
  IO.println "PASS the rational facet enumeration returns both fractional endpoints and only feasible values"

def main : IO Unit := do
  checkEndpoints
  unless RationalUniversalEdgeFactor.compute 0 (3/2) == 0 &&
    RationalUniversalEdgeFactor.compute 1 0 == 0 &&
    RationalUniversalEdgeFactor.compute 1 (3/2) == 0 do
    throw (IO.userError "the exact universal factor on graphs of size at most one changed")
  IO.println "PASS the exact universal enumeration gives zero for the empty graph and both one-vertex rational budgets"
