import DirectedFlowCutGap.AddressedProjectionSourceValidity

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def verifyEdge (tape : Bits) : IO Unit := do
  let D : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let source := EncodedEdgeInput.encode D
  IO.eprintln "Addressed projection and comparison paired edge entry start"
  let found := AddressedSampleFramePairedWires.edgeWithProjectionSourceControls 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 |
    throw (IO.userError "the addressed projection and comparison edge wire returned no cut")
  unless n == 2 && mask.toList.map Vector.toList == [[false,true],[false,false]] &&
      suffix == tape && found.2 > 0 do
    throw (IO.userError "the addressed projection and comparison edge wire changed the original arc or unread tape")
  IO.eprintln s!"PASS original positive paired edge selects only the original arc and retains the exact tape with {found.2} recorded work"

private def verifyVertex (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let source := PhysicalSourceDispatch.input D
  IO.eprintln "Addressed projection and comparison paired vertex entry start"
  let found := AddressedSampleFramePairedWires.vertexWithProjectionSourceControls 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 |
    throw (IO.userError "the addressed projection and comparison vertex wire returned no cut")
  unless n == 3 && mask.toList == [false,true,false] && suffix == tape && found.2 > 0 do
    throw (IO.userError "the addressed projection and comparison vertex wire changed the internal cut or unread tape")
  IO.eprintln s!"PASS original positive paired vertex selects the internal vertex and retains the exact tape with {found.2} recorded work"

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  let emptyVertex := AddressedSampleFramePairedWires.vertexWithProjectionSourceControls 0 [] tape
  let emptyEdge := AddressedSampleFramePairedWires.edgeWithProjectionSourceControls 0 [] tape
  unless emptyVertex.1.isNone && emptyEdge.1.isNone &&
      emptyVertex.2 == (ChargedSourceAssembly.vertex []).2 &&
      emptyEdge.2 == (ChargedSourceAssembly.edge []).2 do
    throw (IO.userError "the addressed projection and comparison paired input changed parser-only failure")
  IO.eprintln "PASS both original paired wires preserve parser-only failure"
  verifyEdge tape
  verifyVertex tape
