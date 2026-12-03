import DirectedFlowCutGap.UnmeteredDispatchBitCounters
import DirectedFlowCutGap.FullPackedRom
import DirectedFlowCutGap.CheckedOriginalWires

open DirectedFlowCutGap BinaryRational DispatchCore

private def recordedInstruction : IO Unit := do
  let table : Vector (Instruction 3) 3 := #v[.request .r0 1,.emit .r0 2,.halt]
  let source := [true,false,true]
  let prior := DispatchSourceCountersAmortized.run table 8 0 source
  let actual := UnmeteredDispatchBitCounters.run table 8 0 source
  match actual.1.eventsReversed,prior.1.1.eventsReversed with
  | [.emit true,.request true],[.emit true,.request true] => pure ()
  | _,_ => throw (IO.userError "unexpected request and emit trace")
  unless actual.1.reason == .halt && actual.1.ticks == prior.1.1.ticks &&
      actual.1.state.source == [false,true] && actual.1.state.source == prior.1.1.state.source &&
      prior.2 == actual.2 do
    throw (IO.userError "counter-only execution changed halt, readback or counters")
  IO.println s!"PASS counter-only dispatcher preserves request, emit and suffix, phase fee {prior.1.2}, counter fee {actual.2}"

private def positivePrefix : IO Unit := do
  let graph : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]], [(0,1)], #v[one,one,one,one]⟩
  let prices := PhysicalBinaryEdgeWire.decodeWithControl graph
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl prices.1.1
  let input := PhysicalSourceDispatch.input line.1.1
  let some (table, _) := (InstructionRom.read 13384 FullPackedRom.source.1).1 |
    throw (IO.userError "the fixed instruction stream did not load")
  let initial := DispatchCore.initial (PhysicalSourceDispatch.parseLabel 48) input
  let actual := UnmeteredDispatchBitCounters.drive table.get CheckedOriginalWires.threshold
    (10000000 : Nat).bits initial [] [] 0
  let state := actual.1.state
  unless input.length == 206 && actual.1.ticks == 10000000 && actual.1.reason == .fuel &&
      state.pc.val == 5833 && state.heap.size == 573082 && state.stack.length == 79 &&
      state.source.isEmpty do
    throw (IO.userError "the bounded original positive-price checkpoint changed")
  IO.println s!"PASS binary counters on bounded original positive-price operand, {actual.1.ticks} ticks, {state.heap.size} cells, PC {state.pc.val}, counter work {actual.2}"

def main : IO Unit := do
  recordedInstruction
  positivePrefix
