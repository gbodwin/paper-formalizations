import DirectedFlowCutGap.AddressedCachedController

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation

private def source : Bits := [true,false,true]
private def firstBase : Bits := [false,false,false,false,false,true,false]
private def logicalZero : Bits := [false,false,false]
private def logicalOne : Bits := [true,false,false]
private def leftField : Bits := [false,false,false,false]
private def firstCell : Cell Bits := .pair leftField logicalOne

private def firstState : IO (BitState 244) := do
  let legacy : BinaryPayloadStore.Store := ⟨firstBase,[⟨(8 : ℕ).bits,[]⟩,⟨(16 : ℕ).bits,[]⟩]⟩
  let starts : AddressedCachedHeapAppend.Sources := ⟨[],(8 : ℕ).bits,(16 : ℕ).bits⟩
  let ready := AddressedCachedHeapAppend.prepare CachedReferenceHeap.empty firstCell starts legacy source
  let some got := AddressedExecutionReadback.execute PayloadTrieReserveCommandProgram.program 20000 ready.1 |
    throw (IO.userError "initial cache preparation did not reach a terminal")
  unless got.state.pc == 137 && got.state.source == source && got.events == [] do
    throw (IO.userError "initial cache preparation did not succeed")
  return got.state

private def checkReads (first : BitState 244) :
    IO (BitState 244 × Registers Bits) := do
  let regs : Registers Bits := ⟨logicalZero,[],[],[]⟩
  let some branch := AddressedCachedReadInstructions.execute (.branch .r0 2 3 4 (5 : Fin 8)) first .r1 firstBase regs |
    throw (IO.userError "branch could not read the live cache")
  let some action := branch.control | throw (IO.userError "branch did not recognize a pair")
  unless action.pc == 5 && action.registers == regs && action.events == [] &&
      branch.heap.heap.take first.heap.length == first.heap do
    throw (IO.userError "branch chose the wrong label or changed the caller")
  let some field := AddressedCachedReadInstructions.execute (.field .r2 .r0 false (6 : Fin 8))
      branch.heap .r1 firstBase regs |
    throw (IO.userError "field could not read the live cache")
  let some selected := field.control | throw (IO.userError "field did not recognize a pair")
  unless selected.pc == 6 && selected.registers.c == leftField && selected.events == [] &&
      field.heap.heap.take branch.heap.heap.length == branch.heap.heap do
    throw (IO.userError "field lost the original padded reference or the earlier heap")
  let some missing := AddressedCachedCellRead.read field.heap .r1 firstBase logicalOne |
    throw (IO.userError "the out-of-range read did not return a result")
  unless missing.cell.isNone && missing.state.registers == first.registers &&
      missing.state.source == source && missing.state.heap.take field.heap.heap.length == field.heap.heap do
    throw (IO.userError "the out-of-range read lost the earlier state")
  IO.println "PASS live branch, padded field, and out-of-range read agree on one retained heap"
  return (missing.state,selected.registers)

private def mixed : Program 9 := fun location =>
  match location.val with
  | 0 => .call 2 1 .r3
  | 1 => .emit .r3 8
  | 2 => .branch .r0 8 8 8 3
  | 3 => .field .r2 .r0 false 4
  | 4 => .request .r1 5
  | 5 => .make .r2 (.pair .r2 .r1) 6
  | 6 => .move .r0 .r1 7
  | 7 => .ret .r0
  | _ => .halt

private def checkMixed (first : BitState 244) : IO Unit := do
  let registers : Registers Bits := ⟨logicalZero,[],[],[]⟩
  let start : AddressedCachedController.Machine 9 := ⟨first,firstBase,logicalOne,registers,[],0⟩
  let some terminal := AddressedCachedController.execute mixed 8 start |
    throw (IO.userError "mixed addressed runner did not reach its terminal")
  let target := (increment true logicalOne).1
  let some added := AddressedCachedCellRead.read terminal.state.physical .r1 terminal.state.base target |
    throw (IO.userError "mixed addressed runner lost the final allocation")
  unless terminal.state.pc == 8 && terminal.state.stack == [] && terminal.state.registers.d == logicalOne &&
      terminal.state.registers.a == logicalZero && terminal.events == [.request true,.emit true] &&
      terminal.state.physical.source == source.tail && terminal.state.base == (57 : ℕ).bits &&
      terminal.state.physical.heap.take first.heap.length == first.heap &&
      added.cell == some (.pair leftField logicalOne) do
    throw (IO.userError "mixed addressed runner disagrees with the register, event, or heap projection")
  IO.println "PASS fixed-table run joins call, branch, field, request, make, move, return, emit and halt"

def main : IO Unit := do
  let first ← firstState
  let (before,regs) ← checkReads first
  let some extent := AddressedRetainedExtent.read before |
    throw (IO.userError "the extent emitter failed on the retained pointer")
  unless extent.1 == (43 : ℕ).bits do
    throw (IO.userError "the emitter recovered the wrong retained extent")
  let some input := (AddressedCachedAllocation.stageRequest before firstBase logicalOne regs .r1
      (7 : Fin 8)).bind AddressedCachedAllocation.finish |
    throw (IO.userError "request did not complete the real append")
  unless input.physical.pc == 137 && input.base == extent.1 && input.next == (increment true logicalOne).1 &&
      input.registers.b == logicalOne && input.pc == 7 && input.events == [.request true] &&
      input.physical.source == source.tail && input.physical.heap.take before.heap.length == before.heap do
    throw (IO.userError "request disagrees with the original counter, tape, event, or physical prefix")
  let some emit := AddressedCachedReadInstructions.execute (.emit .r1 (0 : Fin 8))
      input.physical .r1 input.base input.registers |
    throw (IO.userError "emit could not read the requested bool")
  let some emitted := emit.control | throw (IO.userError "emit did not recognize a flag")
  unless emitted.events == [.emit true] && emitted.pc == 0 && emit.heap.source == source.tail do
    throw (IO.userError "emit disagrees with the requested flag")
  IO.println "PASS a request reads the actual extent, consumes one source bit and feeds a subsequent emit"
  let some made := (AddressedCachedAllocation.stageMake emit.heap input.base input.next emitted.registers .r3
      (.pair .r2 .r1) (1 : Fin 8)).bind AddressedCachedAllocation.finish |
    throw (IO.userError "make did not complete the next real append")
  let old := {made.physical with registers := made.physical.registers.set .r1 first.registers.b}
  let some still := AddressedCachedCellRead.read old .r1 firstBase logicalZero |
    throw (IO.userError "the original root became unreadable")
  let some added := AddressedCachedCellRead.read made.physical .r1 made.base input.next |
    throw (IO.userError "the latest cell became unreadable")
  unless made.base == (57 : ℕ).bits && made.registers.d == input.next && made.events == [] &&
      made.physical.source == source.tail && made.physical.heap.take emit.heap.heap.length == emit.heap.heap &&
      still.cell == some firstCell && added.cell == some (.pair leftField logicalOne) do
    throw (IO.userError "make lost a padded field, the unread tape or the first root")
  IO.println "PASS a subsequent make preserves both exact padded fields and the original version"
  checkMixed first
