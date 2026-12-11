import DirectedFlowCutGap.MeasuredCertifiedAllPaidWire

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def dense : Adjacency 5 := Vector.replicate 5 (Vector.replicate 5 true)
private def denseWeights : Weights 5 := Vector.replicate 5 (Vector.replicate 5 one)

private def chain : Adjacency 3 :=
  #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def chainWeights : Weights 3 :=
  #v[#v[zero,word (1/4),zero],#v[zero,zero,word (3/4)],#v[zero,zero,zero]]

def main : IO Unit := do
  let tape := [true,false,true,false]
  let source := MeasuredRescaleWire.encode dense denseWeights
  let drawn := MeasuredCertifiedAllPaidWire.draw source tape
  match drawn.1 with
  | some ⟨n,frame⟩ =>
    let expected := (RetainedTapeInput.allPairs 5).map fun (s,t) => s != t
    let paid := MeasuredCertifiedAllPaidWire.recordedTotal drawn
    unless n == 5 && frame.bits == expected && frame.bits.countP id == 20 && !frame.defaulted &&
        frame.remaining == (tape,0) && frame.writerWork > 0 &&
        (MeasuredCorridorMaskOutput.read n frame.bits).isSome &&
        paid ≤ MeasuredCertifiedAllPaidWire.sourceBudget source.length do
      throw (IO.userError "the binary certificate, nonloop mask, exact tape or recorded bound changed")
    IO.println s!"PASS dense positive-loop input emits all 20 paid nonloop arcs and preserves tape at {paid} recorded units"
  | none => throw (IO.userError "the dense all-paid input was refused")
  let constrained := MeasuredRescaleWire.encode chain chainWeights
  let refused := MeasuredCertifiedAllPaidWire.draw constrained tape
  unless refused.1.isNone && refused.2 > 0 &&
      refused.2 ≤ MeasuredCertifiedAllPaidWire.sourceBudget constrained.length do
    throw (IO.userError "the positive unpaid residual must refuse within its recorded bound")
  IO.println s!"PASS an unpaid positive residual refuses after {refused.2} recorded units"
  let malformed := MeasuredCertifiedAllPaidWire.draw [] tape
  unless malformed.1.isNone && malformed.2 == (MeasuredRescaleWire.unpackPaid []).2 do
    throw (IO.userError "malformed input must stop at parsing")
  IO.println s!"PASS malformed input charges only {malformed.2} parser units"
