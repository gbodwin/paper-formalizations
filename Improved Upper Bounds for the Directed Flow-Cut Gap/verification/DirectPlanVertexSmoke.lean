import DirectedFlowCutGap.DirectPlanVertex

open DirectedFlowCutGap BinaryArithmetic BinaryRational DirectPlanVertex

def main : IO Unit := do
  let chain : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let p := prepare chain
  let .covers rows := p | throw (IO.userError "unexpected plan")
  unless rows.length == 9 do throw (IO.userError "unexpected row count")
  for t in [[],[true,false,true,false,false],List.replicate 4096 false] do
    for k in [0,1] do
      let some bytes := frame k chain p t | throw (IO.userError "unexpected tape exhaustion")
      let some ⟨n,_,tail⟩ := MeasuredPairedOutputCodec.readVertex bytes |
        throw (IO.userError "invalid vertex frame")
      let expected := (MeasuredPairedOutputCodec.vertex ⟨3,.cut #v[false,true,false],t⟩).1
      unless n == 3 && expected == bytes && tail == t do
        throw (IO.userError "unexpected chain cut or suffix")
      IO.println s!"PASS unit-price chain, internal vertex, {rows.length} rows, confidence {k}, zero draws, suffix {t.length}"
      (← IO.getStdout).flush
