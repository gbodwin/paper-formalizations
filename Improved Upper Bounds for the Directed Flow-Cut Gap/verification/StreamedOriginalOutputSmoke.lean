import DirectedFlowCutGap.SerializedOriginalOutput
open DirectedFlowCutGap BinaryArithmetic BinaryRational

def main (args : List String) : IO Unit := do
  let bits := args.head?.getD "1010"
  unless bits == "1010" do throw (IO.userError "expected tape 1010")
  let tape : Bits := bits.toList.map (fun b => b == '1')
  let empty : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let vertex := SerializedOriginalOutput.vertexStreamed 0 (PhysicalSourceDispatch.input empty) tape
  match vertex.1.bind MeasuredPairedOutputCodec.readVertex with
  | some ⟨0,.cut mask,rest⟩ =>
    unless mask.toList.isEmpty && rest == tape && 0 < vertex.2 do
      throw (IO.userError "serialized vertex output changed the cut, suffix or charge")
  | _ => throw (IO.userError "missing serialized vertex cut")
  let graph : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]], [(0,1)], #v[zero,zero,zero,zero]⟩
  let edge := SerializedOriginalOutput.edgeStreamed 0 (EncodedEdgeInput.encode graph) tape
  match edge.1.bind MeasuredPairedOutputCodec.readEdge with
  | some ⟨2,.cut mask,rest⟩ =>
    unless mask.toList.map Vector.toList == [[false,true],[false,false]] && rest == tape && 0 < edge.2 do
      throw (IO.userError "serialized edge output changed the cut, suffix or charge")
  | _ => throw (IO.userError "missing serialized edge cut")
  unless (SerializedOriginalOutput.edgeStreamed 0 [true] tape).1.isNone do
    throw (IO.userError "a malformed original input produced a serialized result")
  IO.println s!"PASS both original bit frames with streamed instructions, genuine zero-price edge demand, full tape, charges {vertex.2} and {edge.2}"
