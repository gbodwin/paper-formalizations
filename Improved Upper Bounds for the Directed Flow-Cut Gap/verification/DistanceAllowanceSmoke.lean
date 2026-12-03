import DirectedFlowCutGap.TwoSidedGroupedDistanceCover
import DirectedFlowCutGap.MeasuredDirectDemandClosure

open DirectedFlowCutGap
open BinaryArithmetic BinaryRational

private def half : Fraction := ⟨[true], [false, true], by decide⟩

private def dense : Vector (Vector Bool 5) 5 := Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def desired (u v : Fin 5) : Bool :=
  (u == 0 && v == 3) || (u == 1 && v == 4) || (u == 2 && (v == 3 || v == 4))

private def weights : RationalEdgeThresholds.Weights 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if desired u v then one else half

def main : IO Unit := do
  let demanded := RationalEdgeThresholds.demands dense weights
  let choices := TwoSidedGroupedDistanceCover.family dense weights
  unless demanded == ([(0,3),(1,4),(2,3),(2,4)] : List (Fin 5 × Fin 5)) &&
      DistancePotentialCover.Grouped.groupCount dense weights == 3 &&
      TwoSidedGroupedDistanceCover.orientationCount dense weights == 2 &&
      (TwoSidedGroupedDistanceCover.exactFactor dense weights).isNone &&
      DistancePotentialCover.Grouped.allowance dense weights == 3 &&
      TwoSidedGroupedDistanceCover.bestAllowance dense weights == 2 &&
      TwoSidedGroupedDistanceCover.arcBudgetCheck dense weights 2 &&
      !(TwoSidedGroupedDistanceCover.arcBudgetCheck dense weights 1) &&
      0 < choices.length && choices.length ≤ 22 do
    throw (IO.userError "orientation chooser did not select the two reverse threshold groups")
  for cut in choices do
    unless (MeasuredDirectDemandClosure.packedChecks dense demanded (DirectDemandWire.mask cut)).1 do
      throw (IO.userError "a threshold path survived lifting the reversed cuts")
    for u in List.finRange 5 do
      if (u, u) ∈ cut then throw (IO.userError "a nonexistent loop entered the cut")
  IO.println s!"PASS three forward groups and two reverse groups, automatic allowance two and {choices.length} uniform cuts verified in the original orientation"
