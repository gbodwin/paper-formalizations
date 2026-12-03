import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge candidates)
open RationalEdgeThresholds (Weights far)

private def graph : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3) || (u == 3 && v == 1)

private def indicator (cut : Finset (Edge 4)) : Weights 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if (s,t) ∈ cut then BinaryRational.one else BinaryRational.zero

private def reference (demands : List (Edge 4)) (avoid : Finset (Edge 4)) : List (Finset (Edge 4)) :=
  let actual := (RetainedTapeInput.allPairs 4).filter
    (fun e => graph[e.1.val][e.2.val] && !(decide (e ∈ avoid)))
  (actual.sublists.map List.toFinset).filter fun cut => demands.all (far graph (indicator cut))

def main : IO Unit := do
  let avoid : Finset (Edge 4) := {(1,3)}
  let demands : List (Edge 4) := [(0,3),(3,0),(0,1)]
  let reached := candidates graph demands avoid
  unless !reached.isEmpty && decide (reached = reference demands avoid) do
    throw (IO.userError "the Boolean closure changed feasibility or enumeration order")
  IO.println s!"PASS {reached.length} ordered feasible cuts match per-demand rational checks with a cycle, unreachable demand and avoided edge"
  let self : List (Edge 4) := [(0,0)]
  unless (candidates graph self ∅).isEmpty && (reference self ∅).isEmpty do
    throw (IO.userError "the graph closure treated the self-demand as unreachable")
  let noDemands := candidates graph [] avoid
  unless noDemands.length == 16 && decide (noDemands = reference [] avoid) do
    throw (IO.userError "the empty demand list changed candidate enumeration")
  IO.println "PASS self-demand refusal and all 16 ordered candidates with no demands"
