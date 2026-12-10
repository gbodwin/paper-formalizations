import DirectedFlowCutGap.GuardedAlignedEdgeFamily
import DirectedFlowCutGap.OriginalDemandPaidSingleton

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (checkDemandCut)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 38 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    decide ((u.val < 9 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 10) ∨
      (u.val = 10 ∧ 11 ≤ v.val ∧ v.val < 20) ∨ (20 ≤ u.val ∧ u.val+1 = v.val))

private def weights : Weights 38 :=
  let short := word (1/17)
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if u.val < 9 ∧ v.val = 9 then word (((u.val+1 : Nat) : ℚ≥0)/20)
    else if u.val = 9 ∧ v.val = 10 then word (1/20)
    else if u.val = 10 ∧ 11 ≤ v.val ∧ v.val < 20 then word (((29-v.val : Nat) : ℚ≥0)/20)
    else if 20 ≤ u.val ∧ u.val+1 = v.val then short
    else zero

def main : IO Unit := do
  let demands := RationalEdgeThresholds.demands graph weights
  let factor := RationalCheckedCorridorFamily.lowerFactor 38 (RationalEdgeDecomposition.originalTotal graph weights)
  let paid := RationalFactorTunedResidual.paidEdges graph weights factor
  unless factor == 2 && demands.contains (20,37) &&
      !(checkDemandCut graph demands paid) &&
      (DistancePotentialCover.Grouped.edgeCheckedAlignedFamily graph weights).isNone &&
      (DistancePotentialCover.Compatible.checkedAlignedAtOriginal graph graph weights).isNone do
    throw (IO.userError "the fixture failed to distinguish the earlier guards")
  let cuts := GuardedAlignedEdgeFamily.cuts graph weights
  unless cuts.length == 39 && cuts.all (fun cut =>
      checkDemandCut graph demands cut && decide (paid ⊆ cut) &&
      (List.finRange 38).any (fun u => (List.finRange 38).any (fun v =>
        decide (20 ≤ u.val ∧ u.val+1 = v.val ∧ (u,v) ∈ cut)))) do
    throw (IO.userError "a lifted cut omitted a paid edge or an original demanded path")
  IO.println s!"PASS paid residual alignment produces 39 valid cuts with all {paid.card} paid arcs and a retained chain cut in every entry"

  let tiny : Adjacency 1 := Vector.ofFn fun _ => Vector.ofFn fun _ => false
  let tinyWeights : Weights 1 := Vector.ofFn fun _ => Vector.ofFn fun _ => zero
  let old := DistancePotentialCover.Grouped.edgeCheckedAlignedFamily tiny tinyWeights
  unless old.isSome && old == some (GuardedAlignedEdgeFamily.cuts tiny tinyWeights) do
    throw (IO.userError "the dispatcher changed an already admitted grouped family")
  IO.println "PASS the dispatcher preserves an already admitted grouped family"
