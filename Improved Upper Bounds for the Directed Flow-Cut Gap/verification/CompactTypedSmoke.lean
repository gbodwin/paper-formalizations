import DirectedFlowCutGap.CompactTypedFrame
open DirectedFlowCutGap BinaryArithmetic

private def testV {n : ℕ} (v : EncodedVertexSolver.Output n) (t : Bits) : IO Unit := do
  let value := CompactTypedFrame.vertex v t
  unless value.1 == some (MeasuredPairedOutputCodec.vertex ⟨n,v,t⟩).1 do
    throw (IO.userError "vertex frame mismatch")
  let some recovered := value.1.bind MeasuredPairedOutputCodec.readVertex
    | throw (IO.userError "vertex frame decode failed")
  unless recovered.1 == n && recovered.2.2 == t do throw (IO.userError "vertex suffix mismatch")

private def testE {n : ℕ} (e : EncodedEdgeSolver.Output n) (t : Bits) : IO Unit := do
  let value := CompactTypedFrame.edge e t
  unless value.1 == some (MeasuredPairedOutputCodec.edge ⟨n,e,t⟩).1 do
    throw (IO.userError "edge frame mismatch")
  let some recovered := value.1.bind MeasuredPairedOutputCodec.readEdge
    | throw (IO.userError "edge frame decode failed")
  unless recovered.1 == n && recovered.2.2 == t do throw (IO.userError "edge suffix mismatch")

def main : IO Unit := do
  for t in [[],[false,true,false,true,true]] do
    testV (n:=0) .invalid t
    testV (n:=0) (.cut #v[]) t
    testV (n:=2) (.infeasible (0,1)) t
    testV (n:=2) (.cut #v[true,false]) t
    testE (n:=0) .invalid t
    testE (n:=0) (.infeasible none) t
    testE (n:=2) (.infeasible (some (1,0))) t
    testE (n:=0) (.cut #v[]) t
    for i in List.range 16 do
      testE (n:=2) (.cut #v[#v[i.testBit 0,i.testBit 1],#v[i.testBit 2,i.testBit 3]]) t
    IO.println s!"PASS 24 compact typed frames, suffix length {t.length}"
    (← IO.getStdout).flush
