import DirectedFlowCutGap.AddressedCompactFractional

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

def main : IO Unit := do
  let graph : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let tape := (BinarySourceSerialization.run graph).1
  let fuel := AddressedFractionalDispatch.instructionLimit tape.length
  let dispatched := AddressedCompactFractional.output tape fuel
  let some reached := dispatched.1 |
    throw (IO.userError "compact fractional dispatch did not reach its terminal heap")
  let paidPlan := AddressedCompactFractional.readPlan 0 reached.state
  let some (.zero mask) := paidPlan.1 |
    throw (IO.userError "the actual compact terminal heap did not return the zero plan")
  unless tape == [false,false,false] && mask.toList.isEmpty && reached.state.physical.source.isEmpty &&
      decide (reached.events = tape.map Event.request) && reached.operations > 0 && paidPlan.2 > 0 do
    throw (IO.userError "the full fractional path changed its literal events, output or measured work")
  IO.println "PASS the complete compact addressed fractional table and terminal reader returned the empty plan"
