import DirectedFlowCutGap.RetainedCheckedLevelDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

private def A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
private def w : Weights 2 := #v[#v[zero, one], #v[zero, zero]]

def main : IO Unit := do
  let some entry := (RationalCheckedTwoSideOracle.prepareChecked A w (fun _ => false)).1
    | throw (IO.userError "the one-arc certificate should pass")
  let rejected := List.replicate 4 true
  let accepted := List.replicate 4 false
  let suffix := [true, true, false]
  let some ((some cut, _), (rest, reads)) :=
      RetainedCheckedLevelDraw.draw A w 1 entry 2 (rejected ++ accepted ++ suffix)
    | throw (IO.userError "the second stored draw should reach a valid cut")
  unless cut == ({(0, 1)} : Finset (Edge 2)) && rest == suffix && reads == 8 do
    throw (IO.userError "the literal tape must retain the exact unread suffix after rejection and success")
  let some ((none, _), (failedRest, failedReads)) :=
      RetainedCheckedLevelDraw.draw A w 1 entry 2 (rejected ++ rejected ++ suffix)
    | throw (IO.userError "the all-rejected tape should return its failure result")
  unless failedRest == suffix && failedReads == 8 do
    throw (IO.userError "the failure result must preserve its exact suffix")
  IO.eprintln "PASS the retained history draws after one rejection and preserves the 3-bit suffix on success and failure"
  let demandFree : Weights 2 := #v[#v[zero, zero], #v[zero, zero]]
  let some emptyEntry := (RationalCheckedTwoSideOracle.prepareChecked A demandFree (fun _ => false)).1
    | throw (IO.userError "the zero-weight certificate should pass")
  let some ((some emptyCut, _), (unused, used)) :=
      RetainedCheckedLevelDraw.draw A demandFree 1 emptyEntry 1 (false :: suffix)
    | throw (IO.userError "the certified empty cut should be returned")
  unless emptyCut == ∅ && unused == suffix && used == 1 do
    throw (IO.userError "the singleton sampler must retain the suffix after its one-bit trial")
  IO.eprintln "PASS the zero-factor branch offers only the empty cut and keeps the suffix after its one-bit trial"
