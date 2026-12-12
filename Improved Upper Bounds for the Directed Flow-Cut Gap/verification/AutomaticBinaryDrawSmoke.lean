import DirectedFlowCutGap.AutomaticBinaryDraw

open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open AutomaticBinaryDraw (draw bitsNeeded)

private def check (source tape suffix : Bits) (A : Adjacency 2) : Bool :=
  let current := draw source tape
  let reference := AutomaticCheckedDraw.draw source tape
  match current.1.bind MeasuredPairedOutputCodec.readEdge with
  | some ⟨2,.cut mask,rest⟩ => mask == A && rest == suffix &&
      current.1 == reference.1 && reference.2 < current.2
  | _ => false

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)
  let source := MeasuredRescaleWire.encode A w
  let suffix := [false,true,false]
  let count := bitsNeeded source
  let first := List.replicate count false ++ suffix
  let last := List.replicate count true ++ suffix
  unless count == 16 && check source first (first.drop 4) A && check source last suffix A do
    throw (IO.userError "raw-price first draw or final default changed its mask, charge or suffix")
  IO.println "PASS the binary scan charges price work on both ordinary and default draws with identical output bits"
  let empty := MeasuredRescaleWire.encode (n := 0) #v[] #v[]
  let some ⟨0,.cut _,rest⟩ := (draw empty (true::suffix)).1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "the zero graph must emit an empty mask")
  unless rest == suffix && (draw source []).1.isNone && (draw [] first).1.isNone do
    throw (IO.userError "zero-dimensional, short tape or malformed result changed")
  IO.println "PASS the binary scan preserves the empty graph suffix and refuses empty tapes or malformed data"
