import DirectedFlowCutGap.ValidatedOriginalWires

open DirectedFlowCutGap BinaryArithmetic

private def rejectMalformed : IO Unit := do
  let tape : Bits := [true,false]
  let v := ValidatedOriginalWires.vertex 0 [] tape
  let e := ValidatedOriginalWires.edge 0 [] tape
  unless v.1.isNone && e.1.isNone &&
      v.2 == (AddressedCompactSourceInput.vertex []).2 &&
      e.2 == (AddressedCompactSourceInput.edge []).2 do
    throw (IO.userError "a malformed literal source reached beyond parsing")
  IO.println "PASS both binary-validation original entries retain parser-only refusal"

private def checkEmpty : IO Unit := do
  let tape : Bits := [false,true]
  let vertex : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let v := ValidatedOriginalWires.vertex 0 (PhysicalSourceDispatch.input vertex) tape
  let some ⟨0,.cut vMask,vTail⟩ := v.1 |
    throw (IO.userError "the binary-validation vertex entry lost its result")
  unless vMask.toList.isEmpty && vTail == tape do
    throw (IO.userError "the empty vertex cut or tape changed")
  IO.println s!"PASS empty original vertex input preserves its full tape, charge {v.2}"
  let edge : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let e := ValidatedOriginalWires.edge 0 (EncodedEdgeInput.encode edge) tape
  let some ⟨0,.cut eMask,eTail⟩ := e.1 |
    throw (IO.userError "the binary-validation edge entry lost its result")
  unless eMask.toList.isEmpty && eTail == tape do
    throw (IO.userError "the empty edge cut or tape changed")
  IO.println s!"PASS empty original edge input preserves its full tape, charge {e.2}"

def main (args : List String) : IO Unit :=
  match args with
  | [] => rejectMalformed
  | ["empty"] => checkEmpty
  | _ => throw (IO.userError "expected empty or no fixture argument")
