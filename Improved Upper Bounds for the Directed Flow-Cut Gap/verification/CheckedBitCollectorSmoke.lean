import DirectedFlowCutGap.CheckedCompactDispatch

open DirectedFlowCutGap DispatchCore CheckedCompactDispatch CheckedCompactionLayout

private def reached : State 4 :=
  ⟨#[.nil, .flag true, .pair 0 1, .flag false, .pair 2 1, .nil],
    ⟨4,4,4,4⟩, [⟨2,.r0,⟨2,2,2,2⟩⟩], 0, [false,true]⟩

def main : IO Unit := do
  let paid := collectBits reached
  let some layout := paid.1 | throw (IO.userError "no layout was formed")
  unless layout.check reached && layout.owners.toList == [4,2,1,0] &&
    layout.heap.toList == [.pair 1 2,.pair 3 2,.flag true,.nil] &&
    layout.registers == ⟨0,0,0,0⟩ &&
    layout.stack == [⟨2,.r0,⟨1,1,1,1⟩⟩] &&
    paid.2 ≤ collectBitWork reached.heap.size reached.stack.length do
    throw (IO.userError "the reached forwarding map, heap, stack or work changed")
  IO.println s!"PASS shared relocated children, frames and forward table, charge {paid.2}"
  let malformed := {reached with registers := ⟨6,4,4,4⟩}
  let failed := collectBits malformed
  unless failed.1.isNone && 0 < failed.2 &&
    failed.2 ≤ collectBitWork malformed.heap.size malformed.stack.length do
    throw (IO.userError "the unsuccessful scan lost its charge")
  IO.println s!"PASS invalid original address has no proposal and retains charge {failed.2}"
