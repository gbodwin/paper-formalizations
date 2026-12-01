import DirectedFlowCutGap.FastCopiedRecordCharges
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

private def accumulate (total : Nat) (cell : Cell) : Nat :=
  total+(BitRecordCopies.cell cell).2+2

private theorem fold_charge (records : List Cell) (before : Nat) :
    records.foldl accumulate before+1 = before+(BitRecordCopies.snapshot BitRecordCopies.cell records).2 := by
  induction records generalizing before with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.foldl_cons,BitRecordCopies.snapshot,ih,accumulate]
    omega

def load (heap : Array Cell) : Cache heap :=
  ⟨heap.foldl accumulate 1,by
    have ordered := fold_charge heap.toList 1
    rw [Array.foldl_toList] at ordered
    omega⟩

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

def appendWithAddress {heap : Array Cell} (cache : Cache heap) (extra : Cell) :
    (Array Cell × Nat) × Nat :=
  let capacity := heap.size
  let stored := BitRecordCopies.cell extra
  let charge := cache.paid+stored.2+(capacity+1)
  ((heap.push stored.1,capacity),charge)

theorem appended_address {heap : Array Cell} (cache : Cache heap) (extra : Cell) :
    (appendWithAddress cache extra).1.2 = heap.size := rfl

def append {heap : Array Cell} (cache : Cache heap) (extra : Cell) : Array Cell × Nat :=
  let result := appendWithAddress cache extra
  (result.1.1,result.2)

theorem append_eq {heap : Array Cell} (cache : Cache heap) (extra : Cell) :
    append cache extra = BitRecordSequences.append BitRecordCopies.cell heap extra := by
  have filled := BitRecordAllocation.array_append extra heap
  simp only [append,appendWithAddress,BitRecordSequences.append,BitRecordCopies.cell_value,cache.exactCharge,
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

def appends {slots : Nat} : Instruction slots → Bool
  | .make _ _ _ | .request _ _ => true
  | _ => false

def HeapEffect {slots : Nat} (opcode : Instruction slots) (before after : Array Cell) : Prop :=
  if appends opcode then (∃ cell, after = before.push cell) else after = before

private theorem step_heap {slots : Nat} (state : State slots) (opcode : Instruction slots) :
    HeapEffect opcode state.heap (resultingHeap (DispatchCore.step (fun _ => opcode) state)) := by
  simp only [DispatchCore.step]
  cases opcode <;> simp only [HeapEffect,appends,Bool.false_eq_true,ite_false,ite_true]
  case halt => rfl
  case move => rfl
  case call => rfl
  case make destination recipe target =>
    exact ⟨_,allocate_heap state destination (recipe.cell state.registers) target none⟩
  case request destination target =>
    exact ⟨_,allocate_heap {state with source := state.source.tail} destination
      (.flag (state.source.headD false)) target (some (.request (state.source.headD false)))⟩
  case branch source _ _ _ _ =>
    cases state.heap[state.registers.get source]? <;> rfl
  case field dst src right target =>
    cases state.heap[state.registers.get src]? with
    | none => rfl
    | some item => cases item <;> rfl
  case emit source target =>
    cases state.heap[state.registers.get source]? with
    | none => rfl
    | some item => cases item <;> rfl
  case ret source => cases state.stack <;> rfl

theorem advanced_effect {slots : Nat} (state : State slots) (opcode : Instruction slots)
    {next : State slots} {event : Option Event}
    (outcome : DispatchCore.step (fun _ => opcode) state = .advanced next event) :
    HeapEffect opcode state.heap next.heap := by
  simpa only [outcome,resultingHeap] using step_heap state opcode

theorem advanced_heap {slots : Nat} (state : State slots) (opcode : Instruction slots)
    {next : State slots} {event : Option Event}
    (outcome : DispatchCore.step (fun _ => opcode) state = .advanced next event) :
    next.heap = state.heap ∨ ∃ cell, next.heap = state.heap.push cell := by
  have effect := advanced_effect state opcode outcome
  unfold HeapEffect at effect
  split at effect
  · exact Or.inr effect
  · exact Or.inl effect

def afterInstruction {slots : Nat} {heap : Array Cell} (cache : Cache heap)
    (opcode : Instruction slots) (next : Array Cell) (effect : HeapEffect opcode heap next) :
    Cache next :=
  if wrote : appends opcode then
    let last := (next[next.size-1]?).getD .nil
    have appended : next = heap.push last := by
      unfold HeapEffect at effect
      rw [ite_eq_left wrote] at effect
      obtain ⟨extra,added⟩ := effect
      have seen : last = extra := by simp [last,added]
      exact added.trans (congrArg (fun cell => heap.push cell) seen.symm)
    appended.symm ▸ withAppended cache last
  else
    have retained : next = heap := by simpa only [HeapEffect,ite_eq_right wrote] using effect
    retained.symm ▸ cache

end DirectedFlowCutGap.CachedHeapRecords
