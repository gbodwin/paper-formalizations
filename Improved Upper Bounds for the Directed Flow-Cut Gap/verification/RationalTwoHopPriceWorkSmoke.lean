import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge selectAvoiding twoHopSearchWork)

private def isolatedPath : Adjacency 10 := Vector.ofFn fun u => Vector.ofFn fun v =>
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u.val ≥ 3 && v.val ≥ 3 && u != v)

def main : IO Unit := do
  let demands : List (Edge 10) := [(0,2)]
  let price (e : Edge 10) : ℚ≥0 := if e = (0,1) ∨ e = (1,2) then 43 else 1
  let firstArc : Edge 10 := (0,1)
  let secondArc : Edge 10 := (1,2)
  let unrestricted := twoHopSearchWork isolatedPath demands ∅ price
  let singleForbidden := twoHopSearchWork isolatedPath demands {firstArc} price
  let bothForbidden := twoHopSearchWork isolatedPath demands {firstArc,secondArc} price
  unless decide (unrestricted.result = selectAvoiding isolatedPath demands ∅ price ∧
      unrestricted.result = some {firstArc} ∧ singleForbidden.result = some {secondArc} ∧
      bothForbidden.result = none) do
    throw (IO.userError "the measured two-hop fallback changed the exact minimum")
  unless decide (unrestricted.visits = 89 ∧ unrestricted.closureChecks = 90 ∧
      unrestricted.priceChecks = 43) do
    throw (IO.userError "unexpected counts for the tied two-hop route")
  IO.println "PASS tied two-hop route returns its first arc after 89 visits, 90 feasibility checks and 43 price checks"
  unless decide (singleForbidden.visits = 87 ∧ singleForbidden.closureChecks = 88 ∧
      singleForbidden.priceChecks = 42) do
    throw (IO.userError "unexpected counts when one path arc is forbidden")
  IO.println "PASS forbidding the first arc returns the second after 87 visits, 88 feasibility checks and 42 price checks"
  unless decide (bothForbidden.visits = 1 ∧ bothForbidden.closureChecks = 2 ∧
      bothForbidden.priceChecks = 0) do
    throw (IO.userError "unexpected counts when both path arcs are forbidden")
  IO.println "PASS forbidding both path arcs refuses after one visit, two feasibility checks and no price checks"
