import DirectedFlowCutGap.AddressedCompactExecution

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

private def program : Program 9 := fun pc =>
  match pc.val with
  | 0 => .request .r0 1
  | 1 => .make .r1 (.pair .r0 .r0) 2
  | 2 => .field .r2 .r1 true 3
  | 3 => .call 4 6 .r3
  | 4 => .branch .r2 7 7 5 7
  | 5 => .ret .r2
  | 6 => .emit .r3 8
  | _ => .halt

def main : IO Unit := do
  let initial := (AddressedCompactExecution.start (0 : Fin 9) [true,false]).1
  let some run := AddressedCompactExecution.execute program 7 initial |
    throw (IO.userError "the compact controller failed to finish the program")
  let some (extent,_) := AddressedRetainedExtent.read run.state.physical |
    throw (IO.userError "the compact controller lost the stored extent")
  unless decide (run.events = [.request true,.emit true]) && run.state.physical.source == [false] &&
      run.state.pc == 8 && run.state.stack.isEmpty && value run.state.next == 2 && value extent == 6 &&
      run.state.physical.heap.length > initial.physical.heap.length && run.operations > 0 do
    throw (IO.userError "the compact controller changed a logical instruction or its charged result")
  IO.println "PASS compact requests, pair allocation, field access, branch, call, return, emission and halt preserve literal events and suffix"

  let initial := (AddressedCompactExecution.start (0 : Fin 1) [false]).1
  let some rejected := AddressedCompactExecution.execute (fun _ => .branch .r0 0 0 0 0) 0 initial |
    throw (IO.userError "the compact controller failed to report the stopped lookup")
  unless rejected.events.isEmpty && rejected.state.physical.source == [false] &&
      rejected.state.physical.heap.length == initial.physical.heap.length && rejected.operations > 0 do
    throw (IO.userError "the stopped lookup changed the heap or tape or lost its charge")
  IO.println "PASS compact lookup outside the logical extent halts with its charge and no new records"
