import DirectedFlowCutGap.AddressedOriginalWires

open DirectedFlowCutGap BinaryArithmetic

private def vertex (tape : Bits) : IO Unit := do
  let input : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let source := PhysicalSourceDispatch.input input
  let actual := AddressedOriginalWires.vertex 0 .size source tape
  let earlier := PaidFramedVertexWire.vertexWithCost 0 .size source tape
  let some ⟨n,result⟩ := actual.1 | throw (IO.userError "the addressed vertex solver rejected the empty graph")
  let some ⟨prior,expected⟩ := earlier.1 | throw (IO.userError "the reference vertex solver rejected the empty graph")
  let .cut mask := result.output | throw (IO.userError "the addressed vertex solver returned a non-cut")
  let .cut oldMask := expected.output | throw (IO.userError "the reference vertex solver returned a non-cut")
  unless source.length == 3 && n == 0 && n == prior && mask.toList == oldMask.toList &&
      result.suffix == tape && result.suffix == expected.suffix && result.dispatch == expected.dispatch &&
      result.readback == expected.readback && result.roundingAndSelection == expected.roundingAndSelection &&
      actual.2 > 0 do
    throw (IO.userError "the original vertex result or unread tape differs")
  IO.println "PASS the actual addressed vertex source reaches the same cut, work records, and unread random tape"

private def edge (tape : Bits) : IO Unit := do
  let input : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let source := EncodedEdgeInput.encode input
  let actual := AddressedOriginalWires.edge 0 .size source tape
  let earlier := PaidDirectEdgeWire.edgeWithCost 0 .size source tape
  let some ⟨n,result⟩ := actual.1 | throw (IO.userError "the addressed edge solver rejected the empty graph")
  let some ⟨prior,expected⟩ := earlier.1 | throw (IO.userError "the reference edge solver rejected the empty graph")
  let .cut mask := result.output | throw (IO.userError "the addressed edge solver returned a non-cut")
  let .cut oldMask := expected.output | throw (IO.userError "the reference edge solver returned a non-cut")
  unless source.length == 3 && n == 0 && n == prior &&
      mask.toList.map Vector.toList == oldMask.toList.map Vector.toList &&
      result.suffix == tape && result.suffix == expected.suffix && result.dispatch == expected.dispatch &&
      result.readback == expected.readback && result.roundingAndSelection == expected.roundingAndSelection &&
      actual.2 > 0 do
    throw (IO.userError "the original edge result or unread tape differs")
  IO.println "PASS the actual addressed edge source reaches the same cut, work records, and unread random tape"

def main : IO Unit := do
  let tape := [true,false,true]
  vertex tape
  edge tape
