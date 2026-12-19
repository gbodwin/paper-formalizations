import DirectedFlowCutGap.DirectPlanEdge

open DirectedFlowCutGap BinaryArithmetic BinaryRational DirectPlanEdge

def main : IO Unit := do
  let arc : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let data := EncodedEdgeInput.decodeInput arc
  let p := prepare data
  let .covers rows := p | throw (IO.userError "unexpected plan")
  unless rows.length == 13 do throw (IO.userError "unexpected row count")
  IO.println "edge reference plan ready"
  (← IO.getStdout).flush
  for t in [[],[true,false,true,false,false]] do
    let some bytes := frame 0 data p t | throw (IO.userError "unexpected tape exhaustion")
    let some ⟨n,_,tail⟩ := MeasuredPairedOutputCodec.readEdge bytes |
      throw (IO.userError "invalid edge frame")
    let expected := (MeasuredPairedOutputCodec.edge ⟨2,.cut #v[#v[false,true],#v[false,false]],t⟩).1
    unless n == 2 && expected == bytes && tail == t do
      throw (IO.userError "unexpected arc cut or suffix")
    IO.println s!"PASS unit-price edge, demanded arc, {rows.length} rows, zero draws, suffix {t.length}"
    (← IO.getStdout).flush
