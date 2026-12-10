import DirectedFlowCutGap.MeasuredGroupedAlignedFamily

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (checkDemandCut)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def corridor : Adjacency 19 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    decide ((u.val < 17 ∧ v.val = 17) ∨ (u.val = 17 ∧ v.val = 18))

private def weights : Weights 19 :=
  let half := word (1/2)
  Vector.ofFn fun u => Vector.ofFn fun v => if (corridor.get u).get v then half else zero

private def bottleneck : Adjacency 20 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    decide ((u.val < 9 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 10) ∨
      (u.val = 10 ∧ 11 ≤ v.val))

private def bottleneckWeights : Weights 20 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if u.val < 9 ∧ v.val = 9 then word (((u.val+1 : Nat) : ℚ≥0)/20)
    else if u.val = 9 ∧ v.val = 10 then word (1/20)
    else if u.val = 10 ∧ 11 ≤ v.val then word (((29-v.val : Nat) : ℚ≥0)/20)
    else zero

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode corridor weights
  let accepted := MeasuredGroupedAlignedFamily.checkedBuild source
  let some ⟨19,some cuts⟩ := accepted.1 |
    throw (IO.userError "the grouped corridor was not accepted")
  let reference := DistancePotentialCover.Grouped.edgeCheckedAlignedFamily corridor weights
  unless reference == some cuts && cuts.length == 20 &&
      cuts.all (checkDemandCut corridor (RationalEdgeThresholds.demands corridor weights)) &&
      decide (accepted.2 ≤ MeasuredGroupedAlignedFamily.checkedSourceBudget source.length) do
    throw (IO.userError "the guarded literal construction differs from the admitted family")
  IO.println s!"PASS guarded literal construction emits all 20 exact admitted cuts with {accepted.2} recorded units"
  let refusedSource := MeasuredRescaleWire.encode bottleneck bottleneckWeights
  let refused := MeasuredGroupedAlignedFamily.checkedBuild refusedSource
  let some ⟨20,none⟩ := refused.1 |
    throw (IO.userError "the grouped bottleneck did not report structural refusal")
  unless DistancePotentialCover.Grouped.groupCount bottleneck bottleneckWeights == 9 &&
      (DistancePotentialCover.Grouped.edgeCheckedAlignedFamily bottleneck bottleneckWeights).isNone &&
      decide (refused.2 ≤ MeasuredGroupedAlignedFamily.checkedSourceBudget refusedSource.length) do
    throw (IO.userError "the nine-group bottleneck does not match the original guard")
  IO.println s!"PASS nine demand groups exceed the original bottleneck quota, refusal records {refused.2} units"
  let malformed := MeasuredGroupedAlignedFamily.checkedBuild []
  unless malformed.1.isNone && malformed.2 == (MeasuredDistanceCoordinates.prepareRetained []).2 do
    throw (IO.userError "malformed input reached the guard or cut construction")
  IO.println "PASS malformed input stops at the recorded parser"
