import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge candidates selectAvoiding)

private def diamond : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

private def dense : Adjacency 8 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

def main : IO Unit := do
  let demands : List (Edge 4) := [(0,3)]
  let avoid : Finset (Edge 4) := {(0,1),(1,3)}
  let prices : Edge 4 → ℚ≥0 := fun _ => 1
  let reference := (candidates diamond demands avoid).minOn? fun X => ∑ e ∈ X, prices e
  unless decide (selectAvoiding diamond demands avoid prices = reference ∧ reference = none) do
    throw (IO.userError "a forbidden diamond path changed the exhaustive refusal")
  IO.println "PASS an uncuttable forbidden path returns the same refusal as exhaustive selection"
  unless (selectAvoiding dense [(0,7)] {(0,7)} (fun _ => 1)).isNone do
    throw (IO.userError "the full allowed cut cannot remove the forbidden direct arc")
  unless (selectAvoiding dense [(0,0)] ∅ (fun _ => 1)).isNone do
    throw (IO.userError "the full allowed cut cannot separate a self-demand")
  IO.println "PASS the 56-arc dense graph rejects a forbidden direct arc and a self-demand"
