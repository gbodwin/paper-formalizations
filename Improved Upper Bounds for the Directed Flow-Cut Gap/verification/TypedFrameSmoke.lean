import DirectedFlowCutGap.TypedFrameWrite

open DirectedFlowCutGap BinaryArithmetic PairedFrameCodec
open MeasuredPairedOutputCodec (vertexFields edgeFields Fields)

private def checkBits (n : ℕ) (fields : Fields) (paid : Fields × ℕ) (suffix expected : Bits) : IO Unit := do
  let src := inputBits n fields
  let ready := TypedFrameWrite.prepare n paid suffix
  unless ready.1 == src ++ suffix && paid.2 ≤ TypedFrameFields.price n &&
      ready.2 ≤ TypedFrameWrite.extra n + 4*limit n do
    throw (IO.userError s!"typed read or charge mismatch at dimension {n}, tag {fields.tag}")
  let result := run n ready.1
  unless join result.1 == some expected && result.1.map Prod.snd == some suffix &&
      result.2 ≤ PairedFrameStream.budget (limit n) do
    throw (IO.userError s!"frame mismatch at dimension {n}, tag {fields.tag}, tape {suffix}")

private def edge {n : ℕ} (x : EncodedEdgeSolver.Output n) (tape : Bits) : IO Unit :=
  checkBits n (edgeFields x) (TypedFrameFields.edge x) tape (MeasuredPairedOutputCodec.edge ⟨n,x,tape⟩).1

private def vertex {n : ℕ} (x : EncodedVertexSolver.Output n) (tape : Bits) : IO Unit :=
  checkBits n (vertexFields x) (TypedFrameFields.vertex x) tape (MeasuredPairedOutputCodec.vertex ⟨n,x,tape⟩).1

def main : IO Unit := do
  for tape in [[],[true],[false],[false,true,true,false]] do
    edge (n:=0) (.cut #v[]) tape
    vertex (n:=0) (.cut #v[]) tape
    vertex (n:=3) (.infeasible (1,2)) tape
    edge (n:=3) (.infeasible (some (0,2))) tape
    edge (n:=3) (.infeasible none) tape
    edge (n:=3) .invalid tape
    vertex (n:=3) .invalid tape
    for i in List.range 16 do
      vertex (n:=4) (.cut (Vector.ofFn (fun j => i.testBit j.val))) tape
      edge (n:=2) (.cut (Vector.ofFn (fun j => Vector.ofFn (fun k =>
        i.testBit (2*j.val+k.val))))) tape
  IO.println "PASS 156 typed preparations and reference frames, including every two-vertex edge mask and four-vertex vertex mask, all tags, empty masks and four suffixes"
