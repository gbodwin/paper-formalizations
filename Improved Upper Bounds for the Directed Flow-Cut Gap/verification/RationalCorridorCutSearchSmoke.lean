import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge allowedCorridorArcs candidates corridorSearchWork selectAvoiding)
open RationalDemandPathCorridor (corridor)
open scoped NNRat

private def small : Adjacency 5 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 2) || (u == 2 && v == 4) || (u == 1 && v == 3) || (u == 3 && v == 1)

private def position (e : Edge 5) : Nat :=
  if e = (0,2) then 0 else if e = (2,4) then 1 else if e = (1,3) then 2 else 3

private def onPath (v : Fin 11) : Bool := v == 1 || v == 4 || v == 7 || v == 10

private def long : Adjacency 11 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 1 && v == 4) || (u == 4 && v == 7) || (u == 7 && v == 10) ||
    (!onPath u && !onPath v && u != v)

def main : IO Unit := do
  let smallDemands : List (Edge 5) := [(0,4)]
  for mask in [0:16] do
    let price (e : Edge 5) : ℚ≥0 := if mask.testBit (position e) then 1 else 0
    let fee (X : Finset (Edge 5)) : ℚ≥0 := X.sum price
    for avoid in [∅, {(0,2)}, {(0,2),(2,4)}] do
      unless decide (selectAvoiding small smallDemands avoid price =
          (candidates small smallDemands avoid).minOn? fee) do
        throw (IO.userError "corridor search changed the ordered exhaustive minimum")
  IO.println "PASS 48 small comparisons preserve the exhaustive first minimum with zero-price ties and forbidden edges"
  let demands : List (Edge 11) := [(1,10)]
  let route : Finset (Edge 11) := {(1,4),(4,7),(7,10)}
  let price (e : Edge 11) : ℚ≥0 := if e ∈ route then 100 else 1
  unless decide (corridor long demands = route ∧
      selectAvoiding long demands ∅ price = some {(1,4)} ∧
      selectAvoiding long demands {(1,4)} price = some {(4,7)} ∧
      selectAvoiding long demands {(1,4),(4,7)} price = some {(7,10)} ∧
      selectAvoiding long demands route price = none) do
    throw (IO.userError "corridor search changed the long-path minimum or a forbidden-edge result")
  IO.println "PASS a three-arc priced route ignores 42 positive distractors and preserves each ordered choice and refusal"
  let work := corridorSearchWork long demands ∅ price
  unless decide ((allowedCorridorArcs long demands ∅).length = 3 ∧ work.result = some {(1,4)}
      ∧ work.visits + 1 ≤ 16 ∧ work.closureChecks ≤ 2*work.visits ∧ work.priceChecks ≤ work.visits) do
    throw (IO.userError "the counted fallback should explore only the three allowed corridor arcs")
  IO.println s!"PASS the three-arc corridor costs {work.visits} visits, {work.closureChecks} feasibility checks and {work.priceChecks} price checks"
