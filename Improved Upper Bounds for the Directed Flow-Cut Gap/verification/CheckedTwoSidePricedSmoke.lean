import DirectedFlowCutGap.CheckedTwoSidePricedFamily

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge checkDemandCut)

private def graph : Adjacency 6 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    decide ((u.val < 4 ∧ (u.val + 1) % 4 = v.val) ∨ (u.val = 4 ∧ v.val = 5))

private def weights : Weights 6 :=
  let half := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (1 / 2))).1
  let small := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (1 / 32))).1
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if graph[u.val][v.val] then (if u.val = 4 then small else half) else BinaryRational.zero

private def alternating (edge : Edge 6) : Bool := decide (edge.1.val % 2 = 1)

def main : IO Unit := do
  let some checked := (RationalCheckedTwoSideOracle.prepareChecked graph weights alternating).1
    | throw (IO.userError "expected the cycle and isolated light arc to pass the level checks")
  let lightArc : Edge 6 := (4, 5)
  let avoid := RationalOriginalEdgeFamily.light graph weights 1 6
  unless decide (lightArc ∈ avoid) && decide (RationalOriginalEdgeFamily.lightMass graph weights 1 6 ≤ 1 / 4) do
    throw (IO.userError "the positive arc must be below the cutoff and within the light-mass bound")
  let select := CheckedTwoSidePricedFamily.select checked avoid
  let zeroPrice := select (fun _ => 0)
  let expensive := select (fun e => if e = (0, 1) then 100 else 1)
  let family := (RationalOriginalEdgeFamily.buildUsing graph weights 1 6 select).cuts
  let D := RationalEdgeThresholds.demands graph weights
  unless checked.cuts.length == 13 && 0 < family.length && decide ((0, 1) ∉ expensive) do
    throw (IO.userError "expected thirteen checked levels and an affordable nonempty-family history")
  for X in zeroPrice :: expensive :: family do
    unless checkDemandCut graph D X && decide (Disjoint X avoid) do
      throw (IO.userError "a selected cut misses a demand or includes an avoided arc")
  IO.eprintln s!"PASS priced oracle reuses 13 checked levels for {family.length} cuts and avoids a positive light arc"
