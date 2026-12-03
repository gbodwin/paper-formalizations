import DirectedFlowCutGap.DistancePotentialCover
import DirectedFlowCutGap.MeasuredDirectDemandClosure

open DirectedFlowCutGap
open BinaryRational (zero one)

private def dense : Vector (Vector Bool 4) 4 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def between : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u.val < 2 ∧ 2 ≤ v.val then one else zero

private def separate (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 2 && v == 3)

private def separateArcs : Vector (Vector Bool 4) 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => separate u v

private def unit : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => one

def main : IO Unit := do
  let demanded := RationalEdgeThresholds.demands dense between
  unless demanded == ([(0,2),(0,3),(1,2),(1,3)] : List (Fin 4 × Fin 4)) &&
      DistancePotentialCover.sourceCount dense between == 2 &&
      DistancePotentialCover.Grouped.groupCount dense between == 1 &&
      DistancePotentialCover.Grouped.checkedExactFactor dense between == some 1 do
    throw (IO.userError "the two vertices with the same reachable threshold targets were not grouped")
  let cuts := DistancePotentialCover.Grouped.family dense between
  let expected : Finset (Fin 4 × Fin 4) := {(0,2),(0,3),(1,2),(1,3)}
  unless 0 < cuts.length && cuts.length ≤ 10 && cuts.all (· == expected) do
    throw (IO.userError "the grouped family changed the cut or exceeded its horizon")
  for cut in cuts do
    unless (MeasuredDirectDemandClosure.packedChecks dense demanded (DirectDemandWire.mask cut)).1 do
      throw (IO.userError "a threshold path survived grouping")
  IO.println s!"PASS two sources and two destinations coalesced into one group; exact instance factor one, {cuts.length} uniform cuts"
  let noArcs : Vector (Vector Bool 4) 4 := Vector.ofFn fun _ => Vector.ofFn fun _ => false
  unless DistancePotentialCover.Grouped.groupCount noArcs between == 0 &&
      DistancePotentialCover.Grouped.checkedExactFactor noArcs between == some 0 &&
      (DistancePotentialCover.Grouped.family noArcs between).all (· == ∅) do
    throw (IO.userError "empty graph produced a reachable threshold group")
  IO.println "PASS unreachable demands created no groups and produced empty cuts"
  unless DistancePotentialCover.Grouped.groupCount separateArcs unit == 2 &&
      DistancePotentialCover.Grouped.checkedExactFactor separateArcs unit == some 1 &&
      !(DistancePotentialCover.Grouped.arcBudgetCheck separateArcs unit 0) do
    throw (IO.userError "disjoint group increments did not certify exact factor one")
  IO.println "PASS two separate threshold groups have combined allowance one and exact instance factor one"
