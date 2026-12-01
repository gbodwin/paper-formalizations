import DirectedFlowCutGap.ValidatedOriginalWires

open DirectedFlowCutGap DispatchCore BinaryArithmetic

def main : IO Unit := do
  let tape : Bits := [true,false]
  let vertex := ValidatedOriginalWires.vertexCopied 0 [] tape
  let edge := ValidatedOriginalWires.edgeCopied 0 [] tape
  unless vertex.1.isNone && edge.1.isNone &&
      vertex.2 == (AddressedCompactSourceInput.vertex []).2 &&
      edge.2 == (AddressedCompactSourceInput.edge []).2 do
    throw (IO.userError "a malformed source incurred more than the parsing charge")
  IO.println "PASS the two copied-record original entries retain parser-only refusal"

  let table := PhysicalCanonicalChecked.checkedInstructions
  let started := CopiedMemoryDispatch.run table 1 0 (PhysicalSourceDispatch.parseLabel 48) tape
  unless started.1.reason == .fuel && started.1.ticks == 0 &&
      started.1.state.heap.isEmpty && started.1.state.stack.isEmpty &&
      started.1.eventsReversed.isEmpty && started.1.state.source == tape && 0 < started.2 do
    throw (IO.userError "installing the canonical program changed the empty start")
  IO.println s!"PASS charged installation of the canonical {table.size}-slot program, charge {started.2}"
