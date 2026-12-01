import DirectedFlowCutGap.ValidatedOriginalWires

open DirectedFlowCutGap BinaryArithmetic

def main : IO Unit := do
  let tape : Bits := [false,true]
  let emptyVertex : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let v := ValidatedOriginalWires.vertexCopied 0 (PhysicalSourceDispatch.input emptyVertex) tape
  let some ⟨0,.cut vMask,vTail⟩ := v.1 |
    throw (IO.userError "the cached vertex solver did not return an empty cut")
  unless vMask.toList.isEmpty && vTail == tape && 0 < v.2 do
    throw (IO.userError "the cached vertex solver changed the empty cut or unread tape")
  IO.println s!"PASS copied cached vertex solver on an original empty graph, full tape retained, charge {v.2}"

  let emptyEdge : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let e := ValidatedOriginalWires.edgeCopied 0 (EncodedEdgeInput.encode emptyEdge) tape
  let some ⟨0,.cut eMask,eTail⟩ := e.1 |
    throw (IO.userError "the cached edge solver did not return an empty cut")
  unless eMask.toList.isEmpty && eTail == tape && 0 < e.2 do
    throw (IO.userError "the cached edge solver changed the empty cut or unread tape")
  IO.println s!"PASS copied cached edge solver on an original empty graph, full tape retained, charge {e.2}"
