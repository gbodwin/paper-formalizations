import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge requiredSearchWork selectAvoiding)

private def isolatedArc : Adjacency 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u.val ≥ 2 && v.val ≥ 2 && u != v)

def main : IO Unit := do
  let demands : List (Edge 9) := [(0,1)]
  let price (e : Edge 9) : ℚ≥0 := if e = (0,1) then 43 else 1
  let run := requiredSearchWork isolatedArc demands ∅ price
  unless decide (run.result = selectAvoiding isolatedArc demands ∅ price ∧ run.result = some {(0,1)}
      ∧ run.visits = 87 ∧ run.closureChecks = 88) do
    throw (IO.userError "recorded required-arc search changed the exact cut or its count")
  IO.println s!"PASS the price-43 mandatory arc gives {run.visits} visits and {run.closureChecks} feasibility checks"
  let forbidden : Finset (Edge 9) := {(0,1)}
  let refusal := requiredSearchWork isolatedArc demands forbidden price
  unless decide (refusal.result = selectAvoiding isolatedArc demands forbidden price ∧ refusal.result = none
      ∧ refusal.visits = 1 ∧ refusal.closureChecks = 2) do
    throw (IO.userError "forbidden mandatory arc should fail at the root")
  IO.println "PASS a forbidden mandatory direct demand returns none after one visit and two feasibility checks"
