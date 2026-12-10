import DirectedFlowCutGap.MeasuredGuardedAlignedDispatch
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
  let input := MeasuredRescaleWire.encode graph weights
  let measured := MeasuredGuardedAlignedDispatch.build input
  let some ⟨38,some cuts⟩ := measured.1 |
    throw (IO.userError "the shared literal dispatcher refused the paid residual family")
  let exact := PaidResidualAlignedFamily.build graph weights
  let demands := RationalEdgeThresholds.demands graph weights
  let factor := RationalCheckedCorridorFamily.lowerFactor 38 (RationalEdgeDecomposition.originalTotal graph weights)
  let paid := RationalFactorTunedResidual.paidEdges graph weights factor
  unless exact == some cuts && cuts.length == 39 && cuts.all (fun cut =>
        checkDemandCut graph demands cut && decide (paid ⊆ cut)) &&
      decide (measured.2 ≤ MeasuredGuardedAlignedDispatch.sourceBudget input.length) do
    throw (IO.userError "the charged dispatch changed the reference paid-residual family")
  IO.println s!"PASS shared measured dispatch preserves 39 ordered paid-residual cuts and all {paid.card} paid arcs, {measured.2} recorded units"

  let standalone := MeasuredPaidResidualAlignedFamily.build input
  let some ⟨38,some standCuts⟩ := standalone.1 |
    throw (IO.userError "the measured paid-residual constructor refused")
  unless standCuts == cuts && decide (standalone.2 ≤ MeasuredPaidResidualAlignedFamily.sourceBudget input.length) do
    throw (IO.userError "the standalone charged constructor changed the reference")
  IO.println s!"PASS standalone charged paid-residual constructor agrees, {standalone.2} recorded units"

  unless (MeasuredGuardedAlignedDispatch.build []).1.isNone &&
      (MeasuredPaidResidualAlignedFamily.build []).1.isNone do
    throw (IO.userError "malformed input should refuse during parsing")
  IO.println "PASS the shared and standalone routes both refuse malformed input at parsing"
