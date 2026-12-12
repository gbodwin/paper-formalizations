import DirectedFlowCutGap.RowPreparedDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open AddressedReflexiveCorridor (buildRows)
open MeasuredRescaleWire (encode)
open RowPreparedDraw (draw)

private def path (n : ℕ) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val+1=v.val)

private def unit (n : ℕ) : Weights n := Vector.replicate n (Vector.replicate n BinaryRational.one)

def main : IO Unit := do
  let A := path 2
  let w := unit 2
  let source := encode A w
  let tape := List.replicate 16 true ++ [false,true]
  let old := MeasuredPrunedDraw.draw source tape
  let new := draw source tape
  let stage := buildRows A w [true]
  unless old.1.isSome && new.1 == old.1 && new.2 == old.2+stage.2+2 && stage.2 > 0 &&
      RowPreparedScan.added source == stage.2+2 do
    throw (IO.userError "the first-success charge did not stop after the first corridor")
  IO.println "PASS a two-vertex literal shortcut keeps the full output and charges just the first prepared corridor"
  let cheap := encode A (Vector.replicate 2 (Vector.replicate 2 BinaryRational.zero))
  unless draw [] tape == MeasuredPrunedDraw.draw [] tape && (draw [] tape).1.isNone &&
      draw cheap tape == MeasuredPrunedDraw.draw cheap tape && RowPreparedScan.added cheap == 0 &&
      (draw cheap tape).1.isSome && (draw source []).1.isNone do
    throw (IO.userError "malformed, inactive or short tape dispatch changed")
  IO.println "PASS malformed and zero-mass frames skip the corridor fee and a short tape still fails"
  let seven := encode (path 7) (unit 7)
  let bits := List.replicate 64 false ++ [true]
  let result := draw seven bits
  let some ⟨7,.cut mask,rest⟩ := result.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "missing seven-vertex mask")
  unless mask == path 7 && rest == bits.drop 5 && result.2 > 0 do
    throw (IO.userError "searched draw changed the paid arcs or retained tape")
  IO.println "PASS the seven-vertex searched draw with an empty residual returns all six paid arcs and the exact suffix"
