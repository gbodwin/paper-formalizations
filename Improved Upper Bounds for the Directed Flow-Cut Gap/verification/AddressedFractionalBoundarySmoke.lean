import DirectedFlowCutGap.AddressedFractionalWires

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

private def writeZeroPlan : Program 4 := fun pc =>
  match pc.val with
  | 0 => .make .r0 .nil 1
  | 1 => .make .r1 (.flag true) 2
  | 2 => .make .r3 (.pair .r1 .r0) 3
  | _ => .halt

def main : IO Unit := do
  let tape : Bits := [true,false,true]
  let start := (AddressedCachedBootstrap.start (0 : Fin 4) tape).1
  let some actual := AddressedCachedController.execute writeZeroPlan 3 start |
    throw (IO.userError "the terminal fixture did not reach its actual addressed heap")
  let terminal := AddressedFractionalPlan.readPlan 0 actual.state
  let some (.zero mask) := terminal.1 | throw (IO.userError "the terminal reader lost the zero plan")
  unless mask.toList.isEmpty && decide (actual.events = []) && actual.state.physical.source == tape &&
      terminal.2 > 0 do
    throw (IO.userError "the terminal reader changed the mask, tape or charge")
  IO.println "PASS the terminal decoder reads a zero plan directly from the reached addressed heap"
  let vertex := AddressedFractionalWires.vertex 0 .size [] tape
  let edge := AddressedFractionalWires.edge 0 .mass [] tape
  unless vertex.1.isNone && edge.1.isNone && vertex.2 > 0 && edge.2 > 0 do
    throw (IO.userError "an original wire accepted truncation or discarded its parser charge")
  IO.println "PASS both original fractional solver entries reject literal truncation and retain their work"
