import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge candidates selectAvoiding)

private def diamond : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3) || (u == 3 && v == 1)

private def dense : Adjacency 8 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def originalSelect (demands : List (Edge 4)) (avoid : Finset (Edge 4))
    (price : Edge 4 → ℚ≥0) : Option (Finset (Edge 4)) :=
  (candidates diamond demands avoid).minOn? fun cut => ∑ e ∈ cut, price e

def main : IO Unit := do
  let demands : List (Edge 4) := [(0,3)]
  let avoid : Finset (Edge 4) := {(3,1)}
  let free : Edge 4 → ℚ≥0 := fun _ => 0
  let first := selectAvoiding diamond demands avoid free
  unless decide (first = some {(0,1),(0,2)} ∧ first = originalSelect demands avoid free) do
    throw (IO.userError "free feasible cuts lost their first candidate tie")
  IO.println "PASS zero-price reachable diamond preserves the first exhaustive minimum across tied cuts"
  let mixed : Edge 4 → ℚ≥0 := fun e => if e = (2,3) then 1 else 0
  let mixedResult := selectAvoiding diamond demands avoid mixed
  unless decide (mixedResult = some {(0,1),(0,2)} ∧ mixedResult = originalSelect demands avoid mixed) do
    throw (IO.userError "mixed prices changed the first zero-price cut")
  let avoidsFree : Finset (Edge 4) := insert (0,2) avoid
  let fallback := selectAvoiding diamond demands avoidsFree mixed
  unless decide (fallback = originalSelect demands avoidsFree mixed ∧ fallback.isSome) do
    throw (IO.userError "a forbidden free arc changed the positive-cost fallback")
  IO.println "PASS mixed prices and forbidden arcs preserve zero and positive price results"
  let sourceFree : Edge 8 → ℚ≥0 := fun e => if e.1 = 0 then 0 else 1
  let expected : Finset (Edge 8) := (Finset.univ.filter fun e : Edge 8 => e.1 = 0 ∧ e.2 ≠ 0)
  unless decide (selectAvoiding dense [(0,7)] ∅ sourceFree = some expected) do
    throw (IO.userError "the dense free separator did not return the expected seven arcs")
  IO.println "PASS the 56-arc dense graph returns the seven free outgoing arcs for a reachable demand"
