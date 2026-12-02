import DirectedFlowCutGap.ValidatedOriginalWires

open DirectedFlowCutGap BinaryArithmetic

def main : IO Unit := do
  let tape : Bits := [false,true]
  let emptyVertex : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let vertex := ValidatedOriginalWires.vertexWithInstructionRom 0 (PhysicalSourceDispatch.input emptyVertex) tape
  let some ⟨0,.cut vertexMask,vertexTail⟩ := vertex.1 |
    throw (IO.userError "the instruction ROM vertex solver did not return an empty cut")
  unless vertexMask.toList.isEmpty && vertexTail == tape && 0 < vertex.2 do
    throw (IO.userError "the instruction ROM vertex solver changed the cut or unread tape")
  IO.println s!"PASS instruction ROM vertex solver on an original empty graph, full tape retained, charge {vertex.2}"

  let emptyEdge : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let edge := ValidatedOriginalWires.edgeWithInstructionRom 0 (EncodedEdgeInput.encode emptyEdge) tape
  let some ⟨0,.cut edgeMask,edgeTail⟩ := edge.1 |
    throw (IO.userError "the instruction ROM edge solver did not return an empty cut")
  unless edgeMask.toList.isEmpty && edgeTail == tape && 0 < edge.2 do
    throw (IO.userError "the instruction ROM edge solver changed the cut or unread tape")
  IO.println s!"PASS instruction ROM edge solver on an original empty graph, full tape retained, charge {edge.2}"
