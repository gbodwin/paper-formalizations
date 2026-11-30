import DirectedFlowCutGap.AddressedPackedEdgeWire

open DirectedFlowCutGap EncodedEdgeLineInput RawNonnegativeRational

def main : IO Unit := do
  let tape := [true,false,true,false]
  let graph : Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[#v[Code.zero,Code.one],#v[Code.zero,Code.zero]]⟩
  let line := (PhysicalAmplifiedBinaryEdge.lineWithCost graph).1
  let row : FractionalCoverRawCore.RawRow (lineSize 2) := Vector.ofFn fun i =>
    if i == edgeIndex (0,1) then Code.one else Code.zero
  let plan : PhysicalCoverReader.Plan (lineSize 2) := .covers [row]
  let before := PaidDirectEdgeWire.continueWithPlan 0 graph .mass line plan tape
  let after := AddressedEdgeAmplification.edgeWithPlan 0 graph .mass line plan tape
  let some original := before.1 | throw (IO.userError "earlier edge plan execution failed")
  let some reached := after.1 | throw (IO.userError "addressed edge plan execution failed")
  match original.output,reached.output with
  | .cut previous,.cut actual =>
    unless previous == actual && actual[0][1] && reached.suffix == tape &&
        reached.suffix == original.suffix && after.2 > before.2 do
      throw (IO.userError "addressed edge rounds changed the cut or tape, or lost the additional work")
  | _,_ => throw (IO.userError "the one-row line plan did not give an edge cut")
  IO.println "PASS addressed line-plan rounding preserves the one-arc cut and unread tape"
  let rejected := AddressedPackedEdgeWire.edge 0 .mass [] tape
  unless rejected.1.isNone && rejected.2 > 0 do
    throw (IO.userError "the complete addressed edge entry accepted or failed to charge a truncated source")
  IO.println "PASS the addressed rounding edge entry retains the cost of literal source rejection"
