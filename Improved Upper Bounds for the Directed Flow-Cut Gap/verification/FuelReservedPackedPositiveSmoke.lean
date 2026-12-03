import DirectedFlowCutGap.ReservedPackedEdge

open DirectedFlowCutGap BinaryArithmetic BinaryRational

def main : IO Unit := do
  let D : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let source := EncodedEdgeInput.encode D
  let tape := [true,false,true,false]
  IO.eprintln s!"START fuel-reserved packed original edge, source {source.length} bits, tape {tape.length} bits"
  let framed := ReservedPackedEdge.edgeWithFuelReservation 0 source tape
  let some ⟨2,.cut selected,unread⟩ := framed.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "the original input did not produce a serialized cut")
  unless selected.toList.map Vector.toList == [[false,true],[false,false]] && unread == tape do
    throw (IO.userError "unexpected positive-price cut or tape suffix")
  IO.eprintln s!"PASS fuel-reserved packed original edge, demanded positive-price arc and exact unread tape, ledger {framed.2}"
