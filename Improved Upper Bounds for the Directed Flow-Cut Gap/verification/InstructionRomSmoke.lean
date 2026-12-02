import DirectedFlowCutGap.CanonicalInstructionRom

open DirectedFlowCutGap DispatchCore BinaryArithmetic

deriving instance BEq for Register
deriving instance BEq for Recipe
deriving instance BEq for Instruction

private def smallTable : Vector (Instruction 9) 9 := #v[
  .move .r2 .r1 1,
  .make .r0 (.pair .r1 .r2) 2,
  .branch .r0 3 4 5 6,
  .field .r3 .r0 true 4,
  .call 0 5 .r1,
  .ret .r2,
  .request .r0 7,
  .emit .r0 8,
  .halt]

def main : IO Unit := do
  let tape : Bits := [true, false, true, false]
  let source := InstructionRom.write smallTable tape
  let decoded := InstructionRom.read 9 source
  let some (table, rest) := decoded.1 |
    throw (IO.userError "the serialized nine-opcode table did not decode")
  unless table.toArray == smallTable.toArray && rest == tape && 0 < decoded.2 &&
      decoded.2 ≤ InstructionRom.readBudget 9 do
    throw (IO.userError "the table, unread suffix or recorded fee changed")
  let outOfRange := InstructionBitCodec.write (.request .r0 (8 : Fin 9)) tape
  let overlong := [false, true, false, false, false, false] ++ List.replicate 160 true
  unless (InstructionBitCodec.read 3 outOfRange).1.isNone &&
      (InstructionBitCodec.read 9 [true, true, true, true]).1.isNone &&
      (InstructionBitCodec.read 9 (outOfRange.take 4)).1.isNone do
    throw (IO.userError "the decoder accepted a bad tag, label or truncated record")
  let (rejected, paid) := InstructionBitCodec.read 3 overlong
  unless rejected.isNone && paid ≤ InstructionBitCodec.readBudget 3 do
    throw (IO.userError "the decoder exceeded its allowance on an overlong address")
  unless (InstructionRom.read 9 overlong).1.isNone && (InstructionRom.read 9 overlong).2 ≤ InstructionRom.readBudget 9 do
    throw (IO.userError "the loader exceeded its allowance on a rejected program")
  IO.println s!"PASS all nine serialized opcodes, four unread bits and four rejected records, fee {decoded.2}"

  let some (real, spare) := CanonicalInstructionRom.load.1 |
    throw (IO.userError "the canonical serialized table did not decode")
  unless real.toArray == PhysicalCanonicalChecked.checkedInstructions.toArray && spare.isEmpty &&
      CanonicalInstructionRom.load.2 ≤ InstructionRom.readBudget 13384 do
    throw (IO.userError "a canonical row, suffix or recorded fee changed")
  let run := CanonicalInstructionRom.run 1 0 tape
  let some state := run.1 | throw (IO.userError "the cached dispatcher did not accept the serialized program")
  unless decide (state.reason = .fuel) && state.ticks == 0 && state.state.source == tape &&
      CanonicalInstructionRom.load.2 < run.2 do
    throw (IO.userError "the dispatcher changed the zero-fuel observation or lost program setup work")
  IO.println s!"PASS {real.toArray.size}-row canonical ROM through the zero-fuel dispatcher, fee {run.2}"
