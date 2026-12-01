import DirectedFlowCutGap.CheckedValidatedDispatch

open DirectedFlowCutGap DispatchCore

private def toy (pc : Fin 8) : Instruction 8 :=
  match pc.val with
  | 0 => .call 1 5 .r0
  | 1 => .request .r1 2
  | 2 => .make .r2 (.pair .r1 .r1) 3
  | 3 => .field .r2 .r2 false 4
  | 4 => .ret .r2
  | 5 => .emit .r0 6
  | _ => .halt

private def reached : State 4 :=
  ⟨#[.nil,.flag true,.pair 0 1,.flag false,.pair 2 1,.nil],
    ⟨4,4,4,4⟩,[⟨2,.r0,⟨2,2,2,2⟩⟩],0,[false,true]⟩

def main : IO Unit := do
  let operated := CheckedValidatedDispatch.runBits (Vector.ofFn toy) 1 7 0 [true,false,true]
  let out := operated.1
  let [.emit true,.request true] := out.eventsReversed |
    throw (IO.userError "the combined dispatcher changed the literal event trace")
  unless out.reason == .halt && out.ticks == 6 && out.state.pc.val == 6 &&
    out.state.stack.isEmpty && out.state.source == [false,true] &&
    operated.2 ≤ 7*CheckedValidatedDispatch.oneBitWork 8 (7+8+1) 7 do
    throw (IO.userError "the combined dispatch changed its halted state or work")
  IO.println s!"PASS checked binary dispatch preserves call, allocation, field, events and unread bits, charge {operated.2}"
  let prepared := CheckedValidatedPrepare.prepareBits 1 reached
  let malformed := {reached with registers := ⟨6,4,4,4⟩}
  let rejected := CheckedValidatedPrepare.prepareBits 1 malformed
  unless prepared.1.heap.size == 4 && prepared.1.registers == ⟨0,0,0,0⟩ &&
    prepared.1.source == reached.source && rejected.1.heap.size == reached.heap.size &&
    rejected.1.registers == malformed.registers && rejected.1.source == malformed.source &&
    rejected.2 < prepared.2 do
    throw (IO.userError "the combined collector/validator lost its fallback")
  IO.println s!"PASS accepted preparation charge {prepared.2}, invalid address fallback charge {rejected.2}"
