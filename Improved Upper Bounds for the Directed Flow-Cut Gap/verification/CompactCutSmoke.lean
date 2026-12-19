import DirectedFlowCutGap.CompactCutWriter
open DirectedFlowCutGap BinaryArithmetic
open PairedFrameCodec (inputBits)
open MeasuredPairedOutputCodec (vertexFields edgeFields)

private def check (n : ℕ) (name : String) (src target : Bits) : IO Unit := do
  let got := CompactCutWriter.dispatch n src
  unless got.1 == some target do
    throw (IO.userError s!"unexpected output for {name}")
  IO.println s!"PASS {name}, {got.2} recorded physical operations"
  (← IO.getStdout).flush

def main : IO Unit := do
  let rest : Bits := [false,true,true,false]
  let rejected := CompactCutWriter.dispatch 0 (false::rest)
  unless rejected.1.isNone do throw (IO.userError "empty family was accepted")
  IO.println s!"PASS rejected empty family, {rejected.2} recorded physical operations"
  (← IO.getStdout).flush
  let a : EncodedEdgeSolver.Output 0 := .invalid
  check 0 "tag-only edge" (inputBits 0 (edgeFields a) ++ rest)
    (MeasuredPairedOutputCodec.edge ⟨0,a,rest⟩).1
  let b : EncodedVertexSolver.Output 1 := .cut #v[true]
  check 1 "one-vertex mask" (inputBits 1 (vertexFields b) ++ rest)
    (MeasuredPairedOutputCodec.vertex ⟨1,b,rest⟩).1
  let c : EncodedEdgeSolver.Output 2 := .cut #v[#v[false,true],#v[false,false]]
  check 2 "two-vertex edge mask" (inputBits 2 (edgeFields c) ++ rest)
    (MeasuredPairedOutputCodec.edge ⟨2,c,rest⟩).1
