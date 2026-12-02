import DirectedFlowCutGap.StreamedCanonicalInstructionRom

open DirectedFlowCutGap DispatchCore BinaryArithmetic

deriving instance BEq for Register
deriving instance BEq for Recipe
deriving instance BEq for Instruction

private def table : Vector (Instruction 9) 9 := #v[
  .move .r2 .r1 1, .make .r0 (.pair .r1 .r2) 2, .branch .r0 3 4 5 6,
  .field .r3 .r0 true 4, .call 0 5 .r1, .ret .r2, .request .r0 7, .emit .r0 8, .halt]

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  let small := MeasuredIndexedInstructionRom.write table.get tape
  let some (loaded, rest) := (InstructionRom.read 9 small.1).1 |
    throw (IO.userError "the indexed writer did not produce a readable table")
  unless loaded.toArray == table.toArray && rest == tape &&
      small.2 ≤ MeasuredIndexedInstructionRom.budget 9 do
    throw (IO.userError "the indexed writer changed a record, suffix, or bound")
  let generated := StreamedCanonicalInstructionRom.source
  unless generated.1 == CanonicalInstructionRom.source do
    throw (IO.userError "slot generation changed the canonical instruction bytes")
  let actual := StreamedCanonicalInstructionRom.run 1 0 tape
  let some reached := actual.1 |
    throw (IO.userError "the canonical slot writer did not reach the checked dispatcher")
  unless decide (reached.reason = .fuel) && reached.ticks == 0 && reached.state.source == tape &&
      generated.2 ≤ MeasuredIndexedInstructionRom.budget 13384 do
    throw (IO.userError "the checked dispatcher lost the tape or charged above the writer limit")
  IO.println s!"PASS indexed nine-opcode round trip, {generated.1.length} exact canonical bits, writer {generated.2}, zero-fuel total {actual.2}"
