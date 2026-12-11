import DirectedFlowCutGap.MeasuredLooplessSingletonWire

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 :=
  #v[#v[true,true,false],#v[false,false,true],#v[false,false,false]]

private def weights : Weights 3 :=
  #v[#v[word (3/10),word (3/5),zero],#v[zero,zero,word (2/5)],#v[zero,zero,zero]]

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode graph weights
  let tape := [true,false,true]
  let output := MeasuredLooplessSingletonWire.draw source tape
  let exactMask := [false,true,false,false,false,false,false,false,false]
  let paid := MeasuredLooplessSingletonWire.recordedTotal output
  match output.1 with
  | some ⟨n,frame⟩ =>
    unless n == 3 && frame.bits == exactMask && !frame.defaulted && frame.remaining.1 == tape &&
        frame.remaining.2 == 0 && frame.writerWork > 0 &&
        paid ≤ MeasuredLooplessSingletonWire.sourceBudget source.length do
      throw (IO.userError "the serialized mask, unread tape or combined work changed")
    IO.println s!"PASS the exact nine mask bits preserve the full tape and charge {paid} combined units"
  | none => throw (IO.userError "certified source failed to serialize")
  let malformed := MeasuredLooplessSingletonWire.draw [] tape
  unless malformed.1.isNone && malformed.2 == (MeasuredRescaleWire.unpackPaid []).2 do
    throw (IO.userError "malformed source reached the writer")
  IO.println s!"PASS malformed source records only its {malformed.2} parser units"
