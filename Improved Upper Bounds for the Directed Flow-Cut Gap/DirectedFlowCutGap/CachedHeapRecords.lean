import DirectedFlowCutGap.DispatchCore
import DirectedFlowCutGap.IndexedReadCharge
import DirectedFlowCutGap.BitRecordSequences

/-! Track the exact bank snapshot charge across writes. The compiled
lookup and append operations return the old result and the old charge. -/
namespace DirectedFlowCutGap.CachedHeapRecords

open DispatchCore

structure Cache (heap : Array Cell) where
  paid : Nat
  exactCharge : paid = (BitRecordCopies.snapshot BitRecordCopies.cell heap.toList).2

def load (heap : Array Cell) : Cache heap :=
  ⟨(BitRecordCopies.snapshot BitRecordCopies.cell heap.toList).2,rfl⟩

def empty : Cache #[] := ⟨1,rfl⟩

private theorem snapshot_append {A : Type} (copy : A → A × Nat) (records : List A) (extra : A) :
    (BitRecordCopies.snapshot copy (records++[extra])).2 =
      (BitRecordCopies.snapshot copy records).2+(copy extra).2+2 := by
  induction records with
  | nil =>
    simp only [List.nil_append,BitRecordCopies.snapshot]
    omega
  | cons head rest ih =>
    simp only [List.cons_append,BitRecordCopies.snapshot,ih]
    omega

def withAppended {heap : Array Cell} (cache : Cache heap) (extra : Cell) : Cache (heap.push extra) :=
  ⟨cache.paid+(BitRecordCopies.cell extra).2+2,by
    rw [Array.toList_push,snapshot_append,cache.exactCharge]⟩

def lookup {heap : Array Cell} (cache : Cache heap) (index : Nat) : Option Cell × Nat :=
  let address := BinaryNaturalView.encode index
  let read := IndexedReadCharge.read heap address.1
  (read.1,cache.paid+address.2+read.2)

theorem lookup_eq {heap : Array Cell} (cache : Cache heap) (index : Nat) :
    lookup cache index = BitRecordSequences.lookup BitRecordCopies.cell heap index := by
  simp only [lookup,BitRecordSequences.lookup,IndexedReadCharge.read_eq,cache.exactCharge,
    BitRecordCopies.snapshot_value BitRecordCopies.cell heap.toList BitRecordCopies.cell_value]

def append {heap : Array Cell} (cache : Cache heap) (extra : Cell) : Array Cell × Nat :=
  let capacity := heap.size
  let stored := BitRecordCopies.cell extra
  let charge := cache.paid+stored.2+(capacity+1)
  (heap.push stored.1,charge)

theorem append_eq {heap : Array Cell} (cache : Cache heap) (extra : Cell) :
    append cache extra = BitRecordSequences.append BitRecordCopies.cell heap extra := by
  have filled := BitRecordAllocation.array_append extra heap
  simp only [append,BitRecordSequences.append,BitRecordCopies.cell_value,cache.exactCharge,
    BitRecordCopies.snapshot_value BitRecordCopies.cell heap.toList BitRecordCopies.cell_value,
    filled.1,filled.2,Array.toArray_toList]

/-- Transfer the exact charge after a step that retains the heap or appends
one cell. The appended cell is read from the actual next heap. -/
def afterStep {heap : Array Cell} (cache : Cache heap) (size : Nat) (next : Array Cell)
    (prior : size = heap.size) (effect : next = heap ∨ ∃ extra, next = heap.push extra) : Cache next :=
  if stayed : next.size = size then
    have same : next = heap := by
      rcases effect with same | ⟨extra,added⟩
      · exact same
      · rw [added,Array.size_push,prior] at stayed
        omega
    same.symm ▸ cache
  else
    let last := (next[next.size-1]?).getD .nil
    have appended : next = heap.push last := by
      rcases effect with same | ⟨extra,added⟩
      · exact False.elim (stayed ((congrArg Array.size same).trans prior.symm))
      · have seen : last = extra := by
          simp [last,added]
        exact added.trans (congrArg (fun cell => heap.push cell) seen.symm)
    appended.symm ▸ withAppended cache last

private def resultingHeap {slots : Nat} : Step slots → Array Cell
  | .finished _ state | .advanced state _ => state.heap

private theorem allocate_heap {slots : Nat} (state : State slots) (destination : Register)
    (cell : Cell) (target : Fin slots) (event : Option Event) :
    resultingHeap (DispatchCore.allocate state destination cell target event) = state.heap.push cell := by
  cases state
  rfl

private theorem step_heap {slots : Nat} (state : State slots) (opcode : Instruction slots) :
    let heap := resultingHeap (DispatchCore.step (fun _ => opcode) state)
    heap = state.heap ∨ ∃ cell, heap = state.heap.push cell := by
  simp only [DispatchCore.step]
  cases opcode with
  | halt | move | call => exact Or.inl rfl
  | make destination recipe target =>
    exact Or.inr ⟨_,allocate_heap state destination (recipe.cell state.registers) target none⟩
  | request destination target =>
    exact Or.inr ⟨_,allocate_heap {state with source := state.source.tail} destination
      (.flag (state.source.headD false)) target (some (.request (state.source.headD false)))⟩
  | branch source _ _ _ _ =>
    dsimp only
    cases state.heap[state.registers.get source]? <;> exact Or.inl rfl
  | field _ source _ _ | emit source _ =>
    dsimp only
    cases state.heap[state.registers.get source]? with
    | none => exact Or.inl rfl
    | some item => cases item <;> exact Or.inl rfl
  | ret _ => cases state.stack <;> exact Or.inl rfl

theorem advanced_heap {slots : Nat} (state : State slots) (opcode : Instruction slots)
    {next : State slots} {event : Option Event}
    (outcome : DispatchCore.step (fun _ => opcode) state = .advanced next event) :
    next.heap = state.heap ∨ ∃ cell, next.heap = state.heap.push cell := by
  simpa only [outcome,resultingHeap] using step_heap state opcode

end DirectedFlowCutGap.CachedHeapRecords
