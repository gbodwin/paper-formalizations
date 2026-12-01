import DirectedFlowCutGap.CheckedDispatchWork

open DirectedFlowCutGap DispatchCore

private def noAllocation (_ : Fin 1) : Instruction 1 := .move .r0 .r0 0

def main : IO Unit := do
  let fuel : Nat := 2000000
  let source := [true,false,true]
  let observed := CheckedDispatchWork.driveMeasured noAllocation 1 fuel (initial 0 source) [] 0
  unless observed.1.reason == .fuel && observed.1.ticks == fuel &&
    observed.1.eventsReversed.isEmpty && observed.1.state.source == source &&
    observed.1.state.heap.isEmpty && observed.1.state.stack.isEmpty &&
    observed.2 == 2*fuel do
    throw (IO.userError "the measured long run changed the halt, state, events or charge")
  IO.println s!"PASS tail measured dispatcher {observed.1.ticks} steps with recorded charge {observed.2}"
