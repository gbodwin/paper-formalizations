import DirectedFlowCutGap.AddressedPackedVertexWire

open DirectedFlowCutGap BinaryRational

private def path : BinaryFractionalGuesses.Input 3 :=
  ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[zero,one,zero]⟩

private def check (mode : ChargedVertexModes.Mode) (name : String) : IO Unit := do
  let tape := [true,false,true,false]
  let plan : PhysicalCoverReader.Plan 3 := .covers [BinaryFractionalRows.decodeRow path.costs]
  let before := PaidFramedVertexWire.continueWithPlan 0 mode path plan tape
  let after := AddressedPlanAmplification.vertexWithPlan 0 mode path plan tape
  let some original := before.1 | throw (IO.userError s!"{name}: earlier plan execution failed")
  let some reached := after.1 | throw (IO.userError s!"{name}: addressed plan execution failed")
  match original.output,reached.output with
  | .cut previous,.cut actual =>
    unless previous.toList == actual.toList && actual[1] && reached.suffix == tape &&
        reached.suffix == original.suffix && after.2 > before.2 do
      throw (IO.userError s!"{name}: addressed rounds changed the cut or tape, or lost the additional work")
  | _,_ => throw (IO.userError s!"{name}: the one-row plan did not give a cut")
  IO.println s!"PASS {name} addressed plan rounds preserve the one-row path cut and unread tape"

def main : IO Unit := do
  check .mass "mass"
  check .size "size"
  let rejected := AddressedPackedVertexWire.vertex 0 .size [] [true,false]
  unless rejected.1.isNone && rejected.2 > 0 do
    throw (IO.userError "the complete addressed vertex entry accepted or failed to charge a truncated source")
  IO.println "PASS the addressed rounding vertex entry retains the cost of literal source rejection"
