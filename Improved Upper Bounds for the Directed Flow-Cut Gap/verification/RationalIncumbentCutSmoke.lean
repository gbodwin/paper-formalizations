import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge candidates selectAvoiding)

private def diamond : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

private def path : Adjacency 3 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u == 1 && v == 2)

private def isolatedBridge : Adjacency 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u.val ≥ 2 && v.val ≥ 2 && u != v)

def main : IO Unit := do
  let demands : List (Edge 4) := [(0,3)]
  for mask in List.range 16 do
    let prices (e : Edge 4) : ℚ≥0 :=
      let index := if e.1 = 0 then e.2.val - 1 else e.1.val + 1
      if mask.testBit index then 1 else 2
    let reference := (candidates diamond demands ∅).minOn? fun X => ∑ e ∈ X, prices e
    unless decide (selectAvoiding diamond demands ∅ prices = reference ∧ reference.isSome) do
      throw (IO.userError "incumbent pruning changed the first exhaustive cut")
  IO.println "PASS all 16 distinct positive-price assignments on the four diamond arcs preserve the first minimum"
  let cheaperLater (e : Edge 3) : ℚ≥0 := if e = (0,1) then 2 else 1
  unless decide (selectAvoiding path [(0,2)] ∅ cheaperLater = some {(1,2)}) do
    throw (IO.userError "the earlier incumbent discarded a strictly cheaper later cut")
  unless decide (selectAvoiding path [(0,2)] ∅ (fun _ => 1) = some {(0,1)}) do
    throw (IO.userError "the equal-price later cut replaced the first incumbent")
  IO.println "PASS a cheaper later cut replaces the incumbent and an equal-price cut keeps it"
  unless decide (selectAvoiding isolatedBridge [(0,1)] ∅ (fun _ => 1) = some {(0,1)}) do
    throw (IO.userError "the one required arc was lost among the 42 irrelevant arcs")
  IO.println "PASS the 43-arc positive-price graph returns its first-ordered mandatory arc"
