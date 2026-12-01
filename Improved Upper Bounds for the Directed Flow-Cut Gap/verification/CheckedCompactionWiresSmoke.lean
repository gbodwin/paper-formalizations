import DirectedFlowCutGap.CheckedOriginalWires

open DirectedFlowCutGap DispatchCore BinaryArithmetic BinaryRational

private def toy (pc : Fin 8) : Instruction 8 :=
  match pc.val with
  | 0 => .call 1 5 .r0
  | 1 => .request .r1 2
  | 2 => .make .r2 (.pair .r1 .r1) 3
  | 3 => .field .r2 .r2 false 4
  | 4 => .ret .r2
  | 5 => .emit .r0 6
  | _ => .halt

private def checkRelocation : IO Unit := do
  let first : State 4 :=
    ⟨#[.nil, .flag true, .pair 0 1, .flag false, .pair 2 1, .nil],
      ⟨4,4,4,4⟩, [⟨2,.r0,⟨2,2,2,2⟩⟩], 0, [false,true]⟩
  let some compact := CheckedCompactDispatch.collect first |
    throw (IO.userError "the reached state did not compact")
  unless compact.heap.size = 4 && compact.check first do
    throw (IO.userError "the checker did not accept a valid layout")
  let damaged := {compact with owners := compact.owners.setIfInBounds 0 3}
  if damaged.check first then
    throw (IO.userError "the checker accepted an invalid root map")
  let out := CheckedCompactDispatch.run toy 1 7 (initial 0 [true,false,true])
  let [.emit true, .request true] := out.eventsReversed |
    throw (IO.userError "the checked driver changed the literal events")
  unless out.reason == .halt && out.ticks == 6 && out.state.pc.val == 6 &&
      out.state.stack.isEmpty && out.state.source == [false,true] do
    throw (IO.userError "the checked driver changed the completion or unread suffix")
  IO.println "PASS checked heap relocation preserves the reached calls, literal events and unread bits"

private def checkEmpty : IO Unit := do
  let tape : Bits := [false,true]
  let vertex : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let edge : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let v := CheckedOriginalWires.vertex 0 (PhysicalSourceDispatch.input vertex) tape
  let e := CheckedOriginalWires.edge 0 (EncodedEdgeInput.encode edge) tape
  let some ⟨0,.cut vertexMask,vertexTail⟩ := v.1 |
    throw (IO.userError "the checked vertex entry failed on the empty graph")
  let some ⟨0,.cut edgeMask,edgeTail⟩ := e.1 |
    throw (IO.userError "the checked edge entry failed on the empty graph")
  unless vertexMask.toList.isEmpty && edgeMask.toList.isEmpty &&
      vertexTail == tape && edgeTail == tape do
    throw (IO.userError "the empty original cuts changed or consumed tape")
  let badVertex := CheckedOriginalWires.vertex 0 [] tape
  let badEdge := CheckedOriginalWires.edge 0 [] tape
  unless badVertex.1.isNone && badEdge.1.isNone &&
      badVertex.2 == (AddressedCompactSourceInput.vertex []).2 &&
      badEdge.2 == (AddressedCompactSourceInput.edge []).2 do
    throw (IO.userError "a malformed source reached beyond parsing")
  IO.println "PASS both checked original entries return empty cuts and preserve parser-only refusal"

private def checkPositiveEdge : IO Unit := do
  let edge : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let tape : Bits := [true,false,true,false]
  let value := CheckedOriginalWires.edge 0 (EncodedEdgeInput.encode edge) tape
  let some ⟨2,.cut mask,remaining⟩ := value.1 |
    throw (IO.userError "the positive original edge entry did not output a cut")
  unless mask.toList.map Vector.toList == [[false,true],[false,false]] && remaining == tape do
    throw (IO.userError "the original arc or exact four-bit suffix changed")
  IO.println "PASS checked original edge entry returns the complete mask and exact four-bit suffix"

def main (args : List String) : IO Unit :=
  match args with
  | [] => checkRelocation *> checkEmpty
  | ["positive-edge"] => checkPositiveEdge
  | _ => throw (IO.userError "expected positive-edge or no fixture argument")
