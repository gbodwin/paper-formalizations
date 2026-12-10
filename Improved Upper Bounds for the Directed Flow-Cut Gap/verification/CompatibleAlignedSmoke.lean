import DirectedFlowCutGap.GuardedAlignedEdgeFamily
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

def main : IO Unit := do
  let targets := RationalEdgeThresholds.demands graph weights
  unless (List.finRange 9).all (fun i =>
      targets.contains (⟨i.val, by omega⟩, 11) &&
      targets.contains (⟨i.val, by omega⟩, ⟨i.val + 12, by omega⟩)) do
    throw (IO.userError "the fixture lacks a common or a private threshold demand")
  unless DistancePotentialCover.Grouped.groupCount graph weights == 9 &&
      (DistancePotentialCover.Grouped.edgeCheckedAlignedFamily graph weights).isNone do
    throw (IO.userError "equal-target grouping did not encounter nine distinct signatures and refuse")
  let some cuts := DistancePotentialCover.Compatible.checkedAlignedAtOriginal graph graph weights |
    throw (IO.userError "the compatible groups failed their arc budget")
  unless cuts.length == 22 && cuts.all (checkDemandCut graph targets) &&
      GuardedAlignedEdgeFamily.cuts graph weights == cuts do
    throw (IO.userError "a compatible-group cut missed an original demand")
  IO.println "PASS compatible sources have different private demand targets, overcome the shared-arc refusal, and give 22 valid cuts"
