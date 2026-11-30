import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalFourierMotzkin (Row)
open RationalFacetCandidates
open EdgeFactorOrderedGeneration

def main : IO Unit := do
  let rows : List (Row 1) := [⟨fun _ => 1,0⟩,⟨fun _ => -1,1⟩,⟨fun _ => -2,2⟩,⟨fun _ => 0,1⟩]
  let visits := smallTightSubsets rows
  let values := (boundedCandidates rows).map (fun point => point 0)
  unless visits.length == 5 && visits.all (fun tight => tight.length ≤ 1) &&
      values.contains 0 && values.contains 1 && values.all (fun value => 0 ≤ value && value ≤ 1) do
    throw (IO.userError s!"bad bounded search or endpoint certificates {values}")
  IO.println "PASS four redundant and box constraints retain exact endpoints via at most one tight row"
  unless (boundedCandidates ([] : List (Row 0))).length == 1 do
    throw (IO.userError "the empty zero-dimensional system did not produce its unique feasible point")
  IO.println "PASS zero-dimensional feasible system produces one candidate with an empty basis"

  let choices := foldSmallSublistsUntil (fun _ => false)
    (fun (seen : List (List Nat)) part => part :: seen) (List.range 7) 2 []
  unless choices.length == 29 && choices.all (fun choice => choice.length ≤ 2) &&
      choices.eraseDups.length == choices.length && choices.contains [0,6] do
    throw (IO.userError "bounded traversal lost, repeated or visited an oversized choice")
  IO.println "PASS cap two visits all 29 eligible sublists of seven items"
  let first := foldSmallSublistsUntil Option.isSome (fun _ selection => some selection) (List.range 200) 100 none
  unless first == some [] do
    throw (IO.userError "bounded traversal failed to stop at the first result")
  IO.println "PASS stopped after the first eligible subset of 200 items"

  let graph : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  unless RationalUniversalEdgeFactor.streamedActiveRegionMax 1 graph 1 [(0,1)] == 1 do
    throw (IO.userError "the streamed region did not return the exact single-edge factor")
  IO.println "PASS the streamed region attains the single-edge factor at threshold one"
  unless RationalUniversalEdgeFactor.streamedActiveRegionMax 1 graph 0 [] == 0 do
    throw (IO.userError "the zero-weight region did not return factor zero")
  IO.println "PASS the streamed zero-weight region returns factor zero"
