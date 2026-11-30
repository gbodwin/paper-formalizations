import DirectedFlowCutGap.EdgeFactorOrderedGeneration

open DirectedFlowCutGap
open RationalEdgeFactorRegions (Edge)

def main : IO Unit := do
  let all : List (List (Edge 3)) := EdgeFactorOrderedGeneration.foldUntil
    (fun _ => false) (fun seen support => support::seen) []
  unless all.reverse == EdgeFactorOrderedGeneration.edgeLists 3 do
    throw (IO.userError "depth-first traversal changed the exact ordered support list")
  IO.println "PASS all 26 ordered supports on three vertices are visited in the reference order"
  let first : Option (List (Edge 65)) := EdgeFactorOrderedGeneration.foldUntil
    Option.isSome (fun _ support => some support) none
  unless first == some [] do
    throw (IO.userError "the traversal skipped the first support or continued past its stop")
  IO.println "PASS the 65-vertex traversal constructs its first support and stops"
