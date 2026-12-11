import DirectedFlowCutGap.MeasuredFallbackBinaryConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one decode)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def weights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]

def main : IO Unit := do
  let words := MeasuredFallbackBinaryControls.parameters 2 1
  unless decide ((decode words.cutoff).value = 1/8 ∧ (decode words.rate).value = 2 ∧
      (decode words.step).value = 1/4 ∧ words.work > 0) do
    throw (IO.userError "measured binary controls changed one of the rational values")
  let zeroWords := MeasuredFallbackBinaryControls.parameters 0 0
  unless decide ((decode zeroWords.cutoff).value = 0 ∧ (decode zeroWords.rate).value = 0 ∧
      (decode zeroWords.step).value = 0) do
    throw (IO.userError "zero binary controls changed the inverse-of-zero convention")
  IO.println s!"PASS binary cutoff/rate/step exact in the positive and zero cases, work {words.work}/{zeroWords.work}"

  let original := MeasuredFallbackBinaryConstruction.ordinary chain weights
  let previous := MeasuredFallbackConstruction.ordinary chain weights
  unless original.cuts == previous.cuts && original.historyWork > 0 &&
      decide (original.recorded ≤ MeasuredFallbackBinaryConstruction.ordinaryBudget chain weights 2) do
    throw (IO.userError "checked original fallback changed the cuts or exceeded the recorded work cap")
  IO.println s!"PASS checked original fallback retains {original.cuts.length} ordered cuts, recorded {original.historyWork} history units"

  let source := MeasuredRescaleWire.encode chain weights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) true ++ [false,true]
  let measured := MeasuredFallbackBinaryConstruction.drawSource source tape
  let some ⟨2,result⟩ := measured.1.1 | throw (IO.userError "the literal source was rejected")
  let some actual := result.frame | throw (IO.userError "the literal result did not contain a frame")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits source tape |
    throw (IO.userError "the reference result did not contain a frame")
  let invalid := MeasuredFallbackBinaryConstruction.drawSource [] tape
  unless actual.bits == expected.bits && actual.defaulted == expected.defaulted &&
      actual.writerWork == expected.writerWork && actual.remaining == expected.remaining &&
      measured.2 == 0 && invalid.1.1.isNone && invalid.2 == 0 do
    throw (IO.userError "the admitted or malformed literal behavior changed")
  IO.println "PASS admitted literal frame and unread suffix match, malformed source stops without fallback work"
