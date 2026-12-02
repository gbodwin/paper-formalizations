import DirectedFlowCutGap.BitProgramTable

namespace DirectedFlowCutGap.BitRecordCopies

private def pushCopy {A : Type} (copy : A → A × Nat) (prior : Array A × Nat) (item : A) : Array A × Nat :=
  let copied := copy item
  (prior.1.push copied.1, prior.2 + copied.2 + 2)

def snapshotArray {A : Type} (copy : A → A × Nat) (records : Array A) : Array A × Nat :=
  records.foldl (pushCopy copy) (Array.emptyWithCapacity records.size, 1)

private theorem foldCopies {A : Type} (copy : A → A × Nat) (records : List A) (prior : Array A × Nat) :
    let current := records.foldl (pushCopy copy) prior
    let model := snapshot copy records
    current.1.toList = prior.1.toList ++ model.1 ∧ current.2 + 1 = prior.2 + model.2 := by
  induction records generalizing prior with
  | nil => simp [snapshot]
  | cons item later ih =>
    have tail := ih (pushCopy copy prior item)
    dsimp only at tail ⊢
    simp only [List.foldl_cons, snapshot]
    constructor
    · simpa [pushCopy, List.append_assoc] using tail.1
    · have paid := tail.2
      simp only [pushCopy] at paid ⊢
      omega

theorem snapshotArray_eq {A : Type} (copy : A → A × Nat) (records : Array A) :
    snapshotArray copy records = ((snapshot copy records.toList).1.toArray, (snapshot copy records.toList).2) := by
  rw [snapshotArray, ← Array.foldl_toList]
  have agrees := foldCopies copy records.toList (Array.emptyWithCapacity records.size, 1)
  dsimp only at agrees
  apply Prod.ext
  · apply Array.toList_inj.mp
    simpa using agrees.1
  · have paid := agrees.2
    dsimp only
    omega

def snapshotList {A : Type} (copy : A → A × Nat) (records : Array A) : List A × Nat :=
  records.foldr (fun item tail => let head := copy item; (head.1 :: tail.1, head.2 + tail.2 + 2)) ([], 1)

theorem snapshotList_eq {A : Type} (copy : A → A × Nat) (records : Array A) :
    snapshotList copy records = snapshot copy records.toList := by
  rw [snapshotList, ← Array.foldr_toList]
  induction records.toList with
  | nil => rfl
  | cons item later ih => simp only [List.foldr_cons, snapshot, ih]

theorem snapshotArray_work {A : Type} (copy : A → A × Nat) (records : Array A) {work : Nat}
    (paid : ∀ item ∈ records.toList, (copy item).2 ≤ work) :
    (snapshotArray copy records).2 ≤ records.size * (work + 2) + 1 := by
  rw [snapshotArray_eq]
  simpa only [Array.length_toList] using snapshot_work copy records.toList paid

end DirectedFlowCutGap.BitRecordCopies

namespace DirectedFlowCutGap.BitRecordSequences

def lookupFused {A : Type} (copy : A → A × Nat) (records : Array A) (index : Nat) : Option A × Nat :=
  let prepared := BitRecordCopies.snapshotList copy records
  let address := BinaryNaturalView.encode index
  let found := BitIndexedRecords.read prepared.1 address.1
  (found.1, prepared.2 + address.2 + found.2)

@[csimp] theorem lookup_compiler_eq : @lookup = @lookupFused := by
  funext A copy records index
  simp only [lookup, lookupFused, BitRecordCopies.snapshotList_eq]

def appendFused {A : Type} (copy : A → A × Nat) (records : Array A) (extra : A) : Array A × Nat :=
  let prepared := BitRecordCopies.snapshotList copy records
  let value := copy extra
  let added := BitRecordAllocation.append value.1 prepared.1
  (added.1.toArray, prepared.2 + value.2 + added.2)

@[csimp] theorem append_compiler_eq : @append = @appendFused := by
  funext A copy records extra
  simp only [append, appendFused, BitRecordCopies.snapshotList_eq]

def replaceFused {A : Type} (copy : A → A × Nat) (records : Array A) (index : Nat) (item : A) : Array A × Nat :=
  let prepared := BitRecordCopies.snapshotList copy records
  let address := BinaryNaturalView.encode index
  let value := copy item
  let wrote := BitIndexedRecords.write prepared.1 address.1 value.1
  (wrote.1.toArray, prepared.2 + address.2 + value.2 + wrote.2)

@[csimp] theorem replace_compiler_eq : @replace = @replaceFused := by
  funext A copy records index item
  simp only [replace, replaceFused, BitRecordCopies.snapshotList_eq]

end DirectedFlowCutGap.BitRecordSequences

namespace DirectedFlowCutGap.BitProgramTable

open DispatchCore

def installFused {slots : Nat} (table : Vector (Instruction slots) slots) :
    Vector (Instruction slots) slots × Nat :=
  let completed := BitRecordCopies.snapshotArray instruction table.toArray
  let width : completed.1.size = slots := by
    change (BitRecordCopies.snapshotArray instruction table.toArray).1.size = slots
    rw [BitRecordCopies.snapshotArray_eq, BitRecordCopies.snapshot_value instruction table.toArray.toList instruction_value,
      Array.toArray_toList, Vector.size_toArray]
  (⟨completed.1, width⟩, completed.2)

@[csimp] theorem install_compiler_eq : @install = @installFused := by
  funext slots table
  apply Prod.ext
  · apply Vector.toArray_inj.mp
    simp only [install, installFused, BitRecordCopies.snapshotArray_eq]
  · simp only [install, installFused, BitRecordCopies.snapshotArray_eq]

end DirectedFlowCutGap.BitProgramTable
