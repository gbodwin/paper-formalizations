import DirectedFlowCutGap.MeasuredPaidSingletonClosure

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

private def chainGraph : Adjacency 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => s.val+1 == t.val

private def chainWeights : Weights 6 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if s.val+1 == t.val then word (1/5) else zero

def main : IO Unit := do
  let tape := [true,false,true]
  let dense := MeasuredRescaleWire.encode denseGraph denseWeights
  let old := MeasuredFallbackLooplessResidual.run denseGraph denseWeights
  let residual := (BinaryRational.decode old.mass).value
  unless !old.small && residual == 3 && (MeasuredLooplessSingletonWire.draw dense tape).1.isNone do
    throw (IO.userError "the clique case must reach the closure check")
  let accepted := MeasuredPaidSingletonClosure.draw dense tape
  match accepted.1 with
  | some ⟨n,frame⟩ =>
    let expected := [false,true] ++ List.replicate 34 false
    unless n == 6 && frame.bits == expected && !frame.defaulted &&
        frame.remaining == (tape,0) && frame.writerWork > 0 do
      throw (IO.userError "the demanded paid arc or unread tape changed")
    let fee := MeasuredLooplessSingletonWire.recordedTotal accepted
    IO.println s!"PASS exact paid-arc mask at residual mass {(residual : ℚ)}, full tape and {fee} recorded units"
  | none => throw (IO.userError "the disconnected residual clique blocked the paid-arc cut")
  let chain := MeasuredRescaleWire.encode chainGraph chainWeights
  let refused := MeasuredPaidSingletonClosure.draw chain tape
  unless refused.1.isNone && (RationalEdgeThresholds.demands chainGraph chainWeights).contains (0,5) do
    throw (IO.userError "the unpaid chain survives a threshold demand")
  IO.println s!"PASS the unpaid five-arc chain refused the singleton after {refused.2} recorded units"
  let malformed := MeasuredPaidSingletonClosure.draw [] tape
  unless malformed.1.isNone && malformed.2 == (MeasuredRescaleWire.unpackPaid []).2 do
    throw (IO.userError "malformed input reached the closure check")
  IO.println s!"PASS malformed input charged only {malformed.2} parser units"
