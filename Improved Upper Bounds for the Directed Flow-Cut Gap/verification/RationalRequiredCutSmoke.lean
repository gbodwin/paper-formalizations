import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge candidates directDemandArcs selectAvoiding)

private def isolatedArc : Adjacency 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u.val ≥ 2 && v.val ≥ 2 && u != v)

private def diamond : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

def main : IO Unit := do
  let demands : List (Edge 4) := [(0,1),(0,3),(0,1),(3,0)]
  let price (e : Edge 4) : ℚ≥0 := if e = (0,1) then 43 else 1
  let reference := (candidates diamond demands ∅).minOn? fun X => ∑ e ∈ X, price e
  unless decide (directDemandArcs diamond demands = {(0,1)} ∧
      selectAvoiding diamond demands ∅ price = reference ∧ reference.isSome) do
    throw (IO.userError "the required arc changed the first exhaustive minimum")
  unless (selectAvoiding diamond demands {(0,1)} price).isNone do
    throw (IO.userError "a forbidden required arc must yield refusal")
  IO.println "PASS direct demand lower bound keeps the exact mixed-price minimum and forbidden-arc refusal"
  let expensive (e : Edge 9) : ℚ≥0 := if e = (0,1) then 43 else 1
  unless decide (selectAvoiding isolatedArc [(0,1)] ∅ expensive = some {(0,1)}) do
    throw (IO.userError "the expensive mandatory arc was lost among irrelevant cheap arcs")
  IO.println "PASS price 43 still selects the earliest mandatory arc among 42 irrelevant unit-price arcs"
