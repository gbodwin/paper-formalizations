import DirectedFlowCutGap.HeapSizedPlanRead
import DirectedFlowCutGap.TerminalTypedDispatch

open DirectedFlowCutGap DispatchCore

private def program (pc : Fin 4) : Instruction 4 :=
  (#v[.request .r0 1, .emit .r0 2, .make .r3 .nil 3, .halt] : Vector (Instruction 4) 4)[pc.val]

private def noCollection (_ : State 4) : Option (CheckedCompactionLayout.Payload 4) := none

private def start := initial (0 : Fin 4) [true,false,true]

private theorem halts :
    (CheckedCompactionLayout.drive program (fun _ => noCollection) 4 start [] 0).reason ≠ .fuel := by
  decide

private def finished : State 4 × Stop :=
  TerminalTypedDispatch.run program noCollection
    ⟨start,TerminalTypedDispatch.ready_of_drive program noCollection 4 start [] 0 halts⟩

def main : IO Unit := do
  let reached := finished
  unless reached.2 == .halt && reached.1.source == [false,true] &&
      reached.1.heap.size == 2 && reached.1.registers.d == 1 do
    throw (IO.userError "terminal-only dispatcher lost its halted state or unread tape")
  let invalid := HeapSizedPlanRead.read 0 reached.1.heap reached.1.registers.d
  match invalid.1 with
  | some .invalid => pure ()
  | _ => throw (IO.userError "heap-sized reader did not read the returned nil plan")
  IO.println "PASS terminal-only typed dispatch preserved halt, live heap and exact unread tape after request and emit"
  let good := #[Cell.nil,Cell.flag true,Cell.pair 1 0]
  let loop := #[Cell.nil,Cell.flag true,Cell.pair 1 2]
  unless RelocatedReadList.readWord good good.size 2 == RelocatedReadList.readWord good 100 2 &&
      RelocatedReadList.readWord good good.size 2 == some [true] &&
      (RelocatedReadList.readWord loop loop.size 2).isNone &&
      (RelocatedReadList.readWord good good.size 3).isNone do
    throw (IO.userError "heap-sized list decoding disagreed on the chain, cycle or invalid address")
  IO.println "PASS heap-sized word read matched the larger limit and rejected a cycle and out-of-range root"
