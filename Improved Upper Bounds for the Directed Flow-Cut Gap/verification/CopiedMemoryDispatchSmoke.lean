import DirectedFlowCutGap.CopiedMemoryDispatch

open DirectedFlowCutGap DispatchCore CheckedCompactionLayout CheckedCompactDispatch

private def program (pc : Fin 12) : Instruction 12 :=
  match pc.val with
  | 0 => .call 1 8 .r0
  | 1 => .request .r1 2
  | 2 => .make .r2 (.pair .r1 .r1) 3
  | 3 => .branch .r2 10 10 10 4
  | 4 => .field .r2 .r2 false 5
  | 5 => .move .r3 .r2 6
  | 6 => .ret .r3
  | 8 => .emit .r0 9
  | _ => .halt

private def reached : State 4 :=
  ⟨#[.nil,.flag true,.pair 0 1,.flag false,.pair 2 1,.nil],
    ⟨4,4,4,4⟩,[⟨2,.r0,⟨2,2,2,2⟩⟩],0,[false,true]⟩

def main : IO Unit := do
  let tape := [true,false,true,false]
  let table := Vector.ofFn program
  let installed := BitProgramTable.install table
  let returned := CopiedMemoryDispatch.run table 1 9 0 tape
  let expected := CheckedCompactDispatch.run table.get 1 9 (initial 0 tape)
  let [.emit true,.request true] := returned.1.eventsReversed |
    throw (IO.userError "the copied dispatcher changed the literal event trace")
  unless returned.1.reason == .halt && returned.1.ticks == 8 &&
      returned.1.state.stack.isEmpty && returned.1.state.pc.val == 9 &&
      returned.1.state.source == [false,true,false] &&
      returned.1.state.heap == expected.state.heap &&
      returned.1.state.registers == expected.state.registers &&
      installed.2 > 0 && returned.2 > installed.2 do
    throw (IO.userError "the copied dispatcher changed the reached state")
  IO.println s!"PASS copied program installation charge {installed.2} and nine-instruction run charge {returned.2}"

  let collected := collectCopied reached
  let some payload := collected.1 | throw (IO.userError "no copied layout was formed")
  let accepted := payload.checkCopied reached
  let badOwner := {payload with owners := payload.owners.setIfInBounds 0 1}
  let badCell := {payload with heap := payload.heap.setIfInBounds 0 (.flag true)}
  let wrongOwner := badOwner.checkCopied reached
  let wrongCell := badCell.checkCopied reached
  unless accepted.1 && !wrongOwner.1 && !wrongCell.1 &&
      payload.owners.toList == [4,2,1,0] &&
      payload.heap.toList == [.pair 1 2,.pair 3 2,.flag true,.nil] &&
      payload.registers == ⟨0,0,0,0⟩ &&
      payload.stack == [⟨2,.r0,⟨1,1,1,1⟩⟩] &&
      collected.2 ≤ collectCopiedBudget reached.heap.size reached.stack.length 4 &&
      0 < wrongOwner.2 && 0 < wrongCell.2 do
    throw (IO.userError "the copied layout, validation outcome or recorded work changed")
  IO.println s!"PASS copied layout charge {collected.2}, accepted validation {accepted.2}, wrong owner {wrongOwner.2}, wrong cell {wrongCell.2}"

  let malformed := {reached with registers := ⟨6,4,4,4⟩}
  let failed := collectCopied malformed
  let preserved := CheckedCopiedPrepare.prepareCopied 1 malformed
  unless failed.1.isNone && 0 < failed.2 &&
      preserved.1.heap == malformed.heap && preserved.1.registers == malformed.registers &&
      preserved.1.stack == malformed.stack && preserved.1.pc == malformed.pc &&
      preserved.1.source == malformed.source && failed.2 < preserved.2 do
    throw (IO.userError "the copied proposal failure lost its charge or changed its input")
  IO.println s!"PASS failed proposal charge {failed.2} and unchanged fallback charge {preserved.2}"
