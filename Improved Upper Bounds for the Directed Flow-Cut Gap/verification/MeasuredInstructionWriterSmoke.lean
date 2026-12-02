import DirectedFlowCutGap.MeasuredCanonicalRomWriter

open DirectedFlowCutGap DispatchCore BinaryArithmetic

deriving instance BEq for Register
deriving instance BEq for Recipe
deriving instance BEq for Instruction

private def table : Vector (Instruction 9) 9 := #v[
  .move .r2 .r1 1, .make .r0 (.pair .r1 .r2) 2, .branch .r0 3 4 5 6,
  .field .r3 .r0 true 4, .call 0 5 .r1, .ret .r2, .request .r0 7, .emit .r0 8, .halt]

def main : IO Unit := do
  let tape : Bits := [true, false, true, false]
  let written := MeasuredInstructionRomWriter.write table tape
  let loaded := MeasuredInstructionRomWriter.roundtrip table tape
  let some (observed, rest) := loaded.1 |
    throw (IO.userError "the paid instruction table did not round-trip")
  unless written.1 == InstructionRom.write table tape && observed.toArray == table.toArray && rest == tape &&
      written.2 ≤ MeasuredInstructionRomWriter.budget 9 &&
      loaded.2 ≤ MeasuredInstructionRomWriter.budget 9 + InstructionRom.readBudget 9 do
    throw (IO.userError "the paid writer changed an opcode, suffix, or budget")
  let actual := MeasuredCanonicalRomWriter.run 1 0 tape
  let some state := actual.1 |
    throw (IO.userError "the paid canonical writer did not feed the dispatcher")
  unless decide (state.reason = .fuel) && state.ticks == 0 && state.state.source == tape &&
      0 < MeasuredCanonicalRomWriter.encoded.2 && MeasuredCanonicalRomWriter.encoded.2 < actual.2 do
    throw (IO.userError "the paid canonical dispatcher lost the suffix or a setup charge")
  IO.println s!"PASS paid nine-opcode round trip and canonical zero-fuel run, writer {MeasuredCanonicalRomWriter.encoded.2}, total {actual.2}"
