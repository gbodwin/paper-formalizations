import DirectedFlowCutGap.RationalWeightedCycleWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open BinaryRational (Fraction zero)
open UniformCycleEdgeFactor (arc)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def main : IO Unit := do
  let A : Adjacency 4 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let values : Vector Fraction 4 := #v[word (1/3),word (1/2),word (4/5),word (1/7)]
  let w : Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t => if t == s+1 then values.get s else zero
  let source := MeasuredRescaleWire.encode A w
  let some cuts := RationalWeightedCycleWire.build 4 A w |
    throw (IO.userError "the ordered rational cycle did not pass the check")
  if nonempty : 0 < cuts.length then
    let tape := List.replicate (DefaultFamilySampler.tapeBudget cuts.length) false ++ [true,false]
    let some encoded := RationalWeightedCycleWire.draw source tape |
      throw (IO.userError "the original source frame did not produce a draw")
    let some expected := DefaultFamilySampler.draw cuts nonempty tape |
      throw (IO.userError "the reference list sampler refused the tape")
    let some ⟨4,.cut flags,remaining⟩ := MeasuredPairedOutputCodec.readEdge encoded |
      throw (IO.userError "the ordered cycle did not emit a cut frame")
    let crosses := [arc (2 : Fin 4),arc (3 : Fin 4),arc (0 : Fin 4)]
    unless flags == DirectDemandWire.mask expected.1.1 && remaining == expected.2.1 &&
        crosses.any (fun e => decide (e ∈ expected.1.1)) do
      throw (IO.userError "the cycle frame or suffix changed, or the returned cut missed the demand")
    IO.println s!"PASS the original rational cycle frame draws from {cuts.length} slots and preserves {remaining.length} unread tape bits"
    let extra : Adjacency 4 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1 || (s == 0 && t == 2)
    unless (RationalWeightedCycleWire.draw (MeasuredRescaleWire.encode extra w) tape).isNone &&
        (RationalWeightedCycleWire.draw [] tape).isNone do
      throw (IO.userError "a chord or malformed source was accepted")
    IO.println "PASS the checked cycle route refuses a chord and a malformed frame"
  else
    throw (IO.userError "the checked family is empty")
