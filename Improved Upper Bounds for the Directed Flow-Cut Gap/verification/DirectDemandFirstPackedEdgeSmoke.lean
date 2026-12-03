import DirectedFlowCutGap.DirectDemandFirstPackedEdge

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def positive : EncodedEdgeInput.Input 2 :=
  ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩

private def zeroPriceDetour : EncodedEdgeInput.Input 3 :=
  ⟨#v[#v[false,true,true],#v[false,false,true],#v[false,false,false]],[(0,2)],
    Vector.replicate 9 zero⟩

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  let source := EncodedEdgeInput.encode positive
  let direct := MeasuredDirectDemandWire.packedRun source tape
  let fast := DirectDemandFirstPackedEdge.run 0 source tape
  let some ⟨_,.cut mask,rest⟩ := fast.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "no direct cut")
  unless mask.toList.map Vector.toList == [[false,true],[false,false]] &&
      rest == tape && fast.1 == direct.1 && fast.2 == direct.2+4 do
    throw (IO.userError "direct cut or charge changed")
  IO.println s!"PASS positive-price direct cut, exact tape, no fallback charge ({fast.2})"
  let malformed := DirectDemandFirstPackedEdge.run 0 [] tape
  let fallbackInvalid := SerializedOriginalOutput.edgeBinaryPlan 0 [] tape
  unless malformed.1.isNone && malformed.1 == fallbackInvalid.1 && 0 < malformed.2 do
    throw (IO.userError "malformed input was accepted")
  IO.println s!"PASS malformed input follows original fallback ({malformed.2})"
  let detourSource := EncodedEdgeInput.encode zeroPriceDetour
  let rejected := MeasuredDirectDemandWire.packedRun detourSource tape
  unless rejected.1.isNone do
    throw (IO.userError "detour incorrectly accepted by direct cut")
  let fallback := SerializedOriginalOutput.edgeBinaryPlan 0 detourSource tape
  let reached := DirectDemandFirstPackedEdge.run 0 detourSource tape
  let some ⟨_,.cut detourMask,detourTail⟩ := reached.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "detour fallback did not return a cut")
  unless reached.1 == fallback.1 && rejected.2+4 < reached.2 && detourTail == tape do
    throw (IO.userError "packed detour fallback changed frame, tape or use of the charged fallback")
  let rows := detourMask.toList.map Vector.toList
  unless rows[0]?.bind (·[2]?) == some true &&
      (rows[0]?.bind (·[1]?) == some true || rows[1]?.bind (·[2]?) == some true) do
    throw (IO.userError "detour is not separated")
  IO.println s!"PASS zero-price compact binary-counter detour fallback, cut {rows}, exact tape"
