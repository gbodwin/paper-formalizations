import DirectedFlowCutGap.SerializedOriginalOutput

open DirectedFlowCutGap BinaryArithmetic BinaryRational

def main (args : List String) : IO Unit := do
  let [argument, bits] := args |
    throw (IO.userError "expected the confidence and literal tape")
  let some confidence := argument.toNat? |
    throw (IO.userError "invalid confidence")
  unless confidence == 0 && bits == "1010" do
    throw (IO.userError "this fixture expects confidence zero and the tape 1010")
  let graph : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false, true], #v[false, false]], [(0, 1)], #v[one, one, one, one]⟩
  let tape : Bits := bits.toList.map (fun bit => bit == '1')
  let source := EncodedEdgeInput.encode graph
  IO.eprintln s!"START binary-plan output frame, {source.length} source bits and {tape.length} tape bits"
  let framed := SerializedOriginalOutput.edgeBinaryPlan confidence source tape
  let some ⟨2, .cut mask, unread⟩ := framed.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "the framed positive-price edge output did not recover a cut")
  unless mask.toList.map Vector.toList == [[false,true],[false,false]] && unread == tape && 0 < framed.2 do
    throw (IO.userError "the decoded cut, unread tape or recorded fee changed")
  IO.eprintln s!"PASS binary-plan output frame, demanded positive-price edge and exact unread tape, charge {framed.2}"
