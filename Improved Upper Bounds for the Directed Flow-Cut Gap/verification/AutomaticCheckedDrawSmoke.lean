import DirectedFlowCutGap.AutomaticCheckedDraw

open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open AutomaticCheckedDraw (bitsNeeded draw)
open MeasuredPairedOutputCodec (readEdge)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)
  let source := MeasuredRescaleWire.encode A w
  let count := bitsNeeded source
  let suffix := [true,false,true]
  let ordinary : Bits := List.replicate count false ++ suffix
  let selected := draw source ordinary
  let some ⟨2,.cut flags,rest⟩ := selected.1.bind readEdge |
    throw (IO.userError "expected a cut frame")
  unless count == 16 && flags == A && rest == ordinary.drop 4 && selected.2 > 0 do
    throw (IO.userError "first choice must consume one word and preserve its literal suffix")
  IO.println "PASS the graph-only sampler writes the unit arc and preserves all bits after the first four"
  let exhausted := draw source (List.replicate count true ++ suffix)
  let some ⟨2,.cut fallback,unread⟩ := exhausted.1.bind readEdge |
    throw (IO.userError "exhausted trials must still produce a valid frame")
  unless fallback == A && unread == suffix && (draw source [true]).1.isNone &&
      (draw [] ordinary).1.isNone && bitsNeeded [] == 0 do
    throw (IO.userError "default, short tape or malformed graph behavior changed")
  IO.println "PASS sixteen rejected bits select a valid default with the exact suffix and short or malformed input refuses"
