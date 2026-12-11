import DirectedFlowCutGap.MeasuredPaidClosureSequentialDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def paidArc (s t : Fin 6) : Bool := s.val == 0 && t.val == 1

private def cliqueArc (s t : Fin 6) : Bool := 2 ≤ s.val && 2 ≤ t.val && s != t

private def denseGraph : Adjacency 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => paidArc s t || cliqueArc s t

private def denseWeights : Weights 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if paidArc s t then word 1 else if cliqueArc s t then word (1/8) else zero

private def chainGraph : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => s.val+1 == t.val

private def chainWeights : Weights 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if s.val+1 == t.val then word (1/3) else zero

def main : IO Unit := do
  let tape := [true,false,true]
  let dense := MeasuredRescaleWire.encode denseGraph denseWeights
  let accepted := MeasuredPaidSingletonClosure.draw dense tape
  let dispatch := MeasuredPaidClosureSequentialDraw.draw dense tape
  match dispatch.1 with
  | some ⟨n,some frame⟩ =>
    unless n == 6 && frame.bits == [false,true] ++ List.replicate 34 false &&
        frame.remaining == (tape,0) && !frame.defaulted &&
        dispatch.2 == MeasuredLooplessSingletonWire.recordedTotal accepted do
      throw (IO.userError "the early singleton altered the paid cut, tape or fee")
    IO.println s!"PASS closure dispatch emits the certified paid mask with unchanged tape at {dispatch.2} reached units"
  | _ => throw (IO.userError "closure dispatch rejected the disconnected clique")
  let chain := MeasuredRescaleWire.encode chainGraph chainWeights
  let chainTape := List.replicate 48 false
  let refused := MeasuredPaidSingletonClosure.draw chain chainTape
  let fallback := MeasuredFallbackSequentialDraw.drawSource chain chainTape
  let combined := MeasuredPaidClosureSequentialDraw.draw chain chainTape
  unless refused.1.isNone && combined.2 ==
      refused.2+MeasuredLiteralDefaultSampler.recordedTotal fallback.1+fallback.2 do
    throw (IO.userError "refusal did not reach the original sequential fee")
  match combined.1, GuardedAlignedDefaultDraw.drawBits chain chainTape with
  | some ⟨n,some actual⟩, some ⟨older,some expected⟩ =>
    unless n == older && n == 4 && actual.bits == expected.bits &&
        actual.defaulted == expected.defaulted && actual.writerWork == expected.writerWork &&
        actual.remaining == expected.remaining do
      throw (IO.userError "the prior fallback frame was altered")
    IO.println s!"PASS unpaid original demand reaches the prior exact frame and suffix at {combined.2} measured units"
  | _,_ => throw (IO.userError "the prior sequential fallback did not produce a frame")
  let malformed := MeasuredPaidClosureSequentialDraw.draw [] tape
  unless malformed.1.isNone do
    throw (IO.userError "malformed source acquired a frame")
  IO.println s!"PASS malformed source emits no frame at {malformed.2} recorded units"
