import DirectedFlowCutGap.MeasuredCompatibleAlignedFamily
import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (checkDemandCut)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 21 :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (
    (u.val < 9 ∧ (v.val = 9 ∨ v.val = u.val + 12)) ∨
    (u.val = 9 ∧ v.val = 10) ∨ (u.val = 10 ∧ v.val = 11))

private def weights : Weights 21 :=
  let half := word (1/2)
  let quarter := word (1/4)
  let one := word 1
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if u.val < 9 ∧ v.val = u.val + 12 then one
    else if u.val = 9 ∧ v.val = 10 then quarter
    else if (u.val < 9 ∧ v.val = 9) ∨ (u.val = 10 ∧ v.val = 11) then half
    else zero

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
  let input := MeasuredRescaleWire.encode graph weights
  let accepted := MeasuredCompatibleAlignedFamily.build input
  let some ⟨21,some cuts⟩ := accepted.1 |
    throw (IO.userError "the measured compatible corridor was not accepted")
  unless DistancePotentialCover.Compatible.checkedAlignedAtOriginal graph graph weights == some cuts &&
      cuts.length == 22 && cuts.all (checkDemandCut graph (RationalEdgeThresholds.demands graph weights)) &&
      decide (accepted.2 ≤ MeasuredCompatibleAlignedFamily.sourceBudget input.length) do
    throw (IO.userError "the measured compatible corridor differs from the reference")
  IO.println s!"PASS measured compatible alignment produces all 22 exact admitted cuts with {accepted.2} recorded units"

  let input := MeasuredRescaleWire.encode bottleneck bottleneckWeights
  let refused := MeasuredCompatibleAlignedFamily.build input
  let some ⟨20,none⟩ := refused.1 |
    throw (IO.userError "the incompatible bottleneck was not refused")
  unless (DistancePotentialCover.Compatible.checkedAlignedAtOriginal bottleneck bottleneck bottleneckWeights).isNone &&
      decide (refused.2 ≤ MeasuredCompatibleAlignedFamily.sourceBudget input.length) do
    throw (IO.userError "the measured refusal differs from the reference")
  IO.println s!"PASS incompatible target and arc checks keep {refused.2} recorded units on refusal"

  let malformed := MeasuredCompatibleAlignedFamily.build []
  unless malformed.1.isNone && malformed.2 == (MeasuredDistanceCoordinates.prepareRetained []).2 do
    throw (IO.userError "malformed input reached compatible grouping")
  IO.println "PASS the measured compatible route stops malformed input at parsing"
