import DirectedFlowCutGap.CheckedCompactionLayout

/-! A copying collector for the register machine. The collector follows the
four active registers, the saved registers, and the two fields of every
reachable pair. Allocation totals count the original machine instructions. -/
namespace DirectedFlowCutGap.CheckedCompactDispatch

open DispatchCore CheckedCompactionLayout

private structure Copy where
  forwarding : Array Nat
  relocated : Array Cell
  owners : Array Nat

private def copyAddress (heap : Array Cell) (old : Nat) (copy : Copy) :
    Option (Nat × Copy) := do
  let cell ← heap[old]?
  let entry ← copy.forwarding[old]?
  if entry = 0 then
    let next := copy.relocated.size
    return (next, ⟨copy.forwarding.setIfInBounds old (next + 1),
      copy.relocated.push cell, copy.owners.push old⟩)
  else
    return (entry - 1, copy)

private def copyRegisters (heap : Array Cell) (roots : Registers) (copy : Copy) :
    Option (Registers × Copy) := do
  let (a, copy) ← copyAddress heap roots.a copy
  let (b, copy) ← copyAddress heap roots.b copy
  let (c, copy) ← copyAddress heap roots.c copy
  let (d, copy) ← copyAddress heap roots.d copy
  return (⟨a,b,c,d⟩, copy)

private def copyStack {slots : Nat} (heap : Array Cell) :
    List (Frame slots) → List (Frame slots) → Copy → Option (List (Frame slots) × Copy)
  | [], done, copy => some (done.reverse, copy)
  | frame :: rest, done, copy => do
    let (saved, copy) ← copyRegisters heap frame.saved copy
    copyStack heap rest ({frame with saved} :: done) copy

private def complete (heap : Array Cell) : Nat → Nat → Copy → Option Copy
  | 0, cursor, copy =>
    if cursor = copy.relocated.size then some copy else none
  | fuel + 1, cursor, copy => do
    match copy.relocated[cursor]? with
    | none => return copy
    | some (.pair left right) =>
      let (a, copy) ← copyAddress heap left copy
      let (b, copy) ← copyAddress heap right copy
      let next := {copy with relocated := copy.relocated.setIfInBounds cursor (.pair a b)}
      complete heap fuel (cursor + 1) next
    | some .nil | some (.flag _) => complete heap fuel (cursor + 1) copy

def collect {slots : Nat} (state : State slots) : Option (Payload slots) := do
  let initial : Copy := ⟨Array.replicate state.heap.size 0, #[], #[]⟩
  let (registers, copy) ← copyRegisters state.heap state.registers initial
  let (stack, copy) ← copyStack state.heap state.stack [] copy
  let done ← complete state.heap state.heap.size 0 copy
  return ⟨done.relocated, registers, stack, done.owners⟩

def propose {slots : Nat} (threshold : Nat) (_ : Nat) (state : State slots) :
    Option (Payload slots) :=
  if state.heap.size < threshold then none else collect state

def run {slots : Nat} (program : Fin slots → Instruction slots)
    (threshold fuel : Nat) (state : State slots) : Run slots :=
  CheckedCompactionLayout.drive program (propose threshold) fuel state [] 0

end DirectedFlowCutGap.CheckedCompactDispatch
