import DirectedFlowCutGap.MeasuredGuardedAlignedDraw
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
  let input := MeasuredRescaleWire.encode graph weights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget input.length) true ++ [false,true]
  let measured := MeasuredGuardedAlignedDraw.drawSource input tape
  let some ⟨21,recorded⟩ := measured.1 |
    throw (IO.userError "the measured literal sampler refused a well-formed graph")
  let some observed := recorded.frame |
    throw (IO.userError "the measured literal sampler did not supply a frame")
  let some ⟨21,some expected⟩ := GuardedAlignedDefaultDraw.drawBits input tape |
    throw (IO.userError "the reference literal sampler did not supply a frame")
  let total := MeasuredLiteralDefaultSampler.recordedTotal measured
  unless observed.bits == expected.bits && observed.writerWork == expected.writerWork &&
      observed.defaulted && observed.defaulted == expected.defaulted &&
      observed.remaining == expected.remaining && observed.remaining == (tape.drop 25,25) &&
      decide (total ≤ MeasuredGuardedAlignedDraw.sourceBudget input.length) do
    throw (IO.userError "the complete literal frame, suffix or recorded budget differs")
  IO.println s!"PASS measured dispatch and draw preserve all {observed.bits.length} cut bits and the exact suffix, {total} recorded units"

  let bad := MeasuredGuardedAlignedDraw.drawSource [] tape
  unless bad.1.isNone && MeasuredLiteralDefaultSampler.recordedTotal bad == bad.2 do
    throw (IO.userError "the malformed input should have only parsing work")
  IO.println "PASS the complete measured draw keeps only parsing work on malformed input"
