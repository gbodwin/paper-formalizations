import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge candidates selectAvoiding)

private def graph : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3) || (u == 3 && v == 1)

private def dense : Adjacency 6 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def reference (demands : List (Edge 4)) (avoid : Finset (Edge 4)) (price : Edge 4 → ℚ≥0) :
    Option (Finset (Edge 4)) :=
  (candidates graph demands avoid).minOn? fun cut => ∑ e ∈ cut, price e

def main : IO Unit := do
  let avoid : Finset (Edge 4) := {(1,3)}
  let unreachable : List (Edge 4) := [(3,0)]
  let zero : Edge 4 → ℚ≥0 := fun _ => 0
  let empty := selectAvoiding graph unreachable avoid zero
  unless (candidates graph unreachable avoid).length == 16 &&
      decide (empty = some ∅ ∧ empty = reference unreachable avoid zero) do
    throw (IO.userError "the feasible empty cut lost its first zero-cost tie")
  IO.println "PASS empty cut stays first among all 16 zero-cost candidates for an unreachable demand"
  let reached : List (Edge 4) := [(0,3),(0,1)]
  let price : Edge 4 → ℚ≥0 := fun e => if e = (0,1) then 2 else 1
  let selected := selectAvoiding graph reached avoid price
  unless decide (selected = reference reached avoid price ∧ selected.isSome ∧ selected ≠ some ∅) do
    throw (IO.userError "the reachable-demand fallback changed the selected positive cut")
  unless (selectAvoiding graph [(0,0)] avoid zero).isNone do
    throw (IO.userError "the fallback failed to reject a self-demand")
  IO.println "PASS reachable-demand minimization and impossible self-demand refusal are unchanged"
  unless decide (selectAvoiding dense [] ∅ (fun _ => 1) = some ∅) do
    throw (IO.userError "the dense demand-free graph did not return the empty cut")
  IO.println "PASS the 30-arc demand-free graph returns the empty cut"
