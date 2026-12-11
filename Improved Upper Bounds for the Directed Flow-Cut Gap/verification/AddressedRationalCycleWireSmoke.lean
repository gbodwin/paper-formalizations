import DirectedFlowCutGap.AddressedRationalCycleWire

open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open UniformCycleEdgeFactor (arc)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def main : IO Unit := do
  let A : Adjacency 4 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let values : Vector Fraction 4 := #v[word (1/3),word (1/2),word (4/5),word (1/7)]
  let w : Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t => if t == s+1 then values.get s else zero
  let source := MeasuredRescaleWire.encode A w
  let some cuts := (AddressedRationalCycleWire.build 4 A w).1 |
    throw (IO.userError "the literal rational cycle did not pass the shape check")
  if positive : 0 < cuts.length then
    let tapeBudget := DefaultFamilySampler.tapeBudget cuts.length
    let tape : Bits := List.replicate tapeBudget false ++ [true,false]
    let reached := AddressedRationalCycleWire.draw source tape
    let some encoded := reached.1 |
      throw (IO.userError "the original source frame did not produce an addressed draw")
    let some expected := DefaultFamilySampler.draw cuts positive tape |
      throw (IO.userError "the reference list sampler refused the accepted fixture")
    let some ⟨4,.cut flags,remaining⟩ := MeasuredPairedOutputCodec.readEdge encoded |
      throw (IO.userError "the addressed draw did not emit a literal cut frame")
    let crosses := [arc (2 : Fin 4),arc (3 : Fin 4),arc (0 : Fin 4)]
    unless cuts.length == 6 && !expected.1.2 && remaining == expected.2.1 &&
        flags == DirectDemandWire.mask expected.1.1 &&
        crosses.any (fun e => decide (e ∈ expected.1.1)) &&
        decide (reached.2 ≤ AddressedRationalCycleWire.budget 4 source.length) do
      throw (IO.userError "the addressed draw changed the cut, marginal fixture, or unread suffix")
    IO.println s!"PASS the addressed original frame draws from six slots, leaves {remaining.length} bits, and records {reached.2}"

    let exhausted := AddressedRationalCycleWire.draw source (List.replicate tapeBudget true ++ [true,false])
    let some first := cuts.head? | throw (IO.userError "the cycle family has no default cut")
    let some ⟨4,.cut fallback,rest⟩ := exhausted.1.bind MeasuredPairedOutputCodec.readEdge |
      throw (IO.userError "exhausting the bounded rejection did not default")
    unless fallback == DirectDemandWire.mask first && rest == [true,false] &&
        (AddressedRationalCycleWire.draw source [true]).1.isNone do
      throw (IO.userError "exhaustion or short tape changed the literal sampler convention")
    IO.println s!"PASS exhausted attempts default to slot zero and leave two bits, recorded {exhausted.2}"

    let chorded : Adjacency 4 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1 || (s == 0 && t == 2)
    unless (AddressedRationalCycleWire.draw (MeasuredRescaleWire.encode chorded w) tape).1.isNone &&
        (AddressedRationalCycleWire.draw [] tape).1.isNone do
      throw (IO.userError "a chorded or malformed source was accepted")
    IO.println "PASS addressed wire refuses a chord and a malformed frame"
  else
    throw (IO.userError "the checked family was empty")
