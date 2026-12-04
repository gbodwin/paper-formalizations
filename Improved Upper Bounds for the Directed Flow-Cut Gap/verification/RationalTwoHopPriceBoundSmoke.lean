import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge candidates directDemandArcs firstDemandPriceBound selectAvoiding)
open scoped NNRat

private def diamond : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

private def isolatedPath : Adjacency 10 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u.val ≥ 3 && v.val ≥ 3 && u != v)

def main : IO Unit := do
  let demands : List (Edge 4) := [(0,3)]
  let price (e : Edge 4) : ℚ≥0 := if e.1 = 0 then 2 else 1
  let fee (cut : Finset (Edge 4)) : ℚ≥0 := cut.sum price
  let required := directDemandArcs diamond demands
  let lower := firstDemandPriceBound diamond demands required price
  let picked := selectAvoiding diamond demands ∅ price
  unless decide (required = ∅ ∧ lower ∅ = 2 ∧ lower {(0,1)} = 3
      ∧ picked = (candidates diamond demands ∅).minOn? fee ∧ picked = some {(1,3),(2,3)}) do
    throw (IO.userError "disjoint uncovered routes should charge their least remaining arc prices once")
  IO.println "PASS two disjoint diamond routes give price bounds 2 and 3 and preserve the reference minimum"
  let longDemands : List (Edge 10) := [(0,2)]
  let longPrice (e : Edge 10) : ℚ≥0 := if e = (0,1) ∨ e = (1,2) then 43 else 1
  unless decide (selectAvoiding isolatedPath longDemands ∅ longPrice = some {(0,1)}
      ∧ selectAvoiding isolatedPath longDemands {(0,1)} longPrice = some {(1,2)}
      ∧ selectAvoiding isolatedPath longDemands {(0,1),(1,2)} longPrice = none) do
    throw (IO.userError "weighted path cut changed with irrelevant arcs or forbidden edges")
  IO.println "PASS a price-43 two-arc path with 42 irrelevant arcs keeps the first tie and both forbidden-edge outcomes"
