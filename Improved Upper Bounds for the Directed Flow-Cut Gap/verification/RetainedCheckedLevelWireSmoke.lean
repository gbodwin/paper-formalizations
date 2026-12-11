import DirectedFlowCutGap.RetainedCheckedLevelWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)

private def A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
private def w : Weights 2 := #v[#v[zero, one], #v[zero, zero]]

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode A w
  let labels := List.replicate 4 false
  let suffix := [true, true, false]
  let tape := List.replicate 4 true ++ List.replicate 4 false ++ suffix
  let some ⟨n, ((some cut, _), (rest, used))⟩ := RetainedCheckedLevelWire.draw source labels 1 2 tape
    | throw (IO.userError "the original source and supplied label row should pass")
  if shape : n = 2 then
    let exactCut : Finset (RationalExactEdgeOracle.Edge 2) := shape ▸ cut
    unless exactCut == {(0, 1)} && rest == suffix && used == 8 do
      throw (IO.userError "the decoded source draw must return the original cut and exact unread tape")
  else throw (IO.userError "the source draw must preserve the decoded dimension")
  unless (RetainedCheckedLevelWire.draw [] labels 1 2 tape).isNone &&
      (RetainedCheckedLevelWire.draw source labels.tail 1 2 tape).isNone &&
      (RetainedCheckedLevelWire.draw source labels 0 2 tape).isNone do
    throw (IO.userError "malformed sources, short masks, and zero scales must decline")
  IO.eprintln "PASS literal graph and side rows draw the original cut with the exact suffix and decline malformed inputs"
