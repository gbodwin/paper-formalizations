import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge incumbentSearchWork selectAvoiding)

private def isolatedArc : Adjacency 9 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u.val ≥ 2 && v.val ≥ 2 && u != v)

private def diamond : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

def main : IO Unit := do
  let earlier := incumbentSearchWork isolatedArc [(0,1)] ∅ (fun _ => 1)
  unless decide (earlier.result = some {(0,1)} ∧ earlier.visits = 87 ∧ earlier.closureChecks = 88) do
    throw (IO.userError "the mandatory earliest arc changed the recorded search")
  IO.println s!"PASS first ordered arc on 43-arc graph gives {earlier.visits} visits and {earlier.closureChecks} feasibility checks"
  let demands : List (Edge 4) := [(0,3)]
  let fee (e : Edge 4) : ℚ≥0 := if e.1 = 0 then 2 else 1
  let run := incumbentSearchWork diamond demands ∅ fee
  unless decide (run.result = selectAvoiding diamond demands ∅ fee ∧ run.result = some {(1,3),(2,3)}
      ∧ run.visits < 31 ∧ run.closureChecks ≤ 2*run.visits) do
    throw (IO.userError "the measured search changed the selected positive-price cut or count bounds")
  IO.println s!"PASS measured positive-cost diamond returns the exact cut in {run.visits} visits"
