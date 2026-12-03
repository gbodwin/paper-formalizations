import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge candidates selectAvoiding)

private def diamond : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3) || (u == 3 && v == 1)

private def denseBridge : Adjacency 8 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u != 7 && v != 7 && u != v) || (u == 7 && v == 0)

def main : IO Unit := do
  let demands : List (Edge 4) := [(0,3),(3,0)]
  let avoid : Finset (Edge 4) := {(3,1)}
  for mask in List.range 16 do
    let prices (e : Edge 4) : ℚ≥0 :=
      if mask.testBit ((e.1.val + e.2.val) % 4) then 1 else 2
    let reference := (candidates diamond demands avoid).minOn? fun X => ∑ e ∈ X, prices e
    unless decide (selectAvoiding diamond demands avoid prices = reference ∧ reference.isSome) do
      throw (IO.userError "positive-price pruning changed ordered minimum selection")
  IO.println "PASS sixteen strictly positive price assignments preserve the first exhaustive minimum"
  let result := selectAvoiding denseBridge [(7,0)] ∅ (fun _ => 1)
  unless decide (result = some {(7,0)}) do
    throw (IO.userError "the last-ordered mandatory bridge did not give the singleton cut")
  IO.println "PASS the 43-arc positive-price graph returns its last-ordered mandatory bridge"
