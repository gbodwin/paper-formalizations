import DirectedFlowCutGap.BitRecordCopies
import DirectedFlowCutGap.BitRecordAllocation

/-! Sequential record-memory operations with explicit bit copies of the
payload and charged binary addresses. -/
namespace DirectedFlowCutGap.BitRecordSequences

open BinaryArithmetic

def lookup {A : Type} (copy : A → A × Nat) (records : Array A) (index : Nat) : Option A × Nat :=
  let prepared := BitRecordCopies.snapshot copy records.toList
  let address := BinaryNaturalView.encode index
  let found := BitIndexedRecords.read prepared.1 address.1
  (found.1,prepared.2+address.2+found.2)

theorem lookup_value {A : Type} (copy : A → A × Nat) (records : Array A) (index : Nat)
    (exactCopy : ∀ item, (copy item).1 = item) :
    (lookup copy records index).1 = records[index]? := by
  simp only [lookup,BitRecordCopies.snapshot_value copy records.toList exactCopy,
    BitIndexedRecords.array_read,BinaryNaturalView.encode_value]

def snapshotBudget (space perRecord : Nat) : Nat := space*(perRecord+2)+1

def indexBudget (space : Nat) : Nat :=
  16*(space.size+1)^2+BitIndexedRecords.scanBound space space.size

theorem lookup_work {A : Type} (copy : A → A × Nat) (records : Array A) {index space perRecord : Nat}
    (exactCopy : ∀ item, (copy item).1 = item) (each : ∀ item ∈ records.toList, (copy item).2 ≤ perRecord)
    (bounds : index ≤ space) (extent : records.size ≤ space) :
    (lookup copy records index).2 ≤ snapshotBudget space perRecord+indexBudget space := by
  have prepared := (BitRecordCopies.snapshot_work copy records.toList each).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa only [Array.length_toList] using extent)) 1)
  have encoding := (BinaryNaturalView.encode_paid index).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size bounds) 1) 2))
  have scanned := (BitIndexedRecords.natural_read records bounds).2.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right extent 1))
  unfold lookup snapshotBudget indexBudget BitIndexedRecords.scanBound
  simp only [BitRecordCopies.snapshot_value copy records.toList exactCopy,BinaryNaturalView.encode_bits]
  exact (Nat.add_le_add (Nat.add_le_add prepared encoding) scanned).trans_eq (by omega)

def append {A : Type} (copy : A → A × Nat) (records : Array A) (extra : A) : Array A × Nat :=
  let prepared := BitRecordCopies.snapshot copy records.toList
  let value := copy extra
  let added := BitRecordAllocation.append value.1 prepared.1
  (added.1.toArray,prepared.2+value.2+added.2)

theorem append_value {A : Type} (copy : A → A × Nat) (records : Array A) (extra : A)
    (exactCopy : ∀ item, (copy item).1 = item) :
    (append copy records extra).1 = records.push extra := by
  simp only [append,BitRecordCopies.snapshot_value copy records.toList exactCopy,exactCopy,
    (BitRecordAllocation.array_append extra records).1,Array.toArray_toList]

theorem append_work {A : Type} (copy : A → A × Nat) (records : Array A) (extra : A)
    {space perRecord : Nat} (exactCopy : ∀ item, (copy item).1 = item)
    (each : ∀ item ∈ records.toList, (copy item).2 ≤ perRecord) (new : (copy extra).2 ≤ perRecord)
    (extent : records.size ≤ space) :
    (append copy records extra).2 ≤ snapshotBudget space perRecord+perRecord+(space+1) := by
  have prepared := (BitRecordCopies.snapshot_work copy records.toList each).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa only [Array.length_toList] using extent)) 1)
  have scanned := (BitRecordAllocation.array_append extra records).2
  unfold append snapshotBudget
  simp only [BitRecordCopies.snapshot_value copy records.toList exactCopy,exactCopy,scanned]
  omega

def replace {A : Type} (copy : A → A × Nat) (records : Array A) (index : Nat) (item : A) : Array A × Nat :=
  let prepared := BitRecordCopies.snapshot copy records.toList
  let address := BinaryNaturalView.encode index
  let newValue := copy item
  let wrote := BitIndexedRecords.write prepared.1 address.1 newValue.1
  (wrote.1.toArray,prepared.2+address.2+newValue.2+wrote.2)

theorem replace_value {A : Type} (copy : A → A × Nat) (records : Array A) (index : Nat) (item : A)
    (exactCopy : ∀ item, (copy item).1 = item) :
    (replace copy records index item).1 = records.setIfInBounds index item := by
  simp only [replace,BitRecordCopies.snapshot_value copy records.toList exactCopy,exactCopy,
    BitIndexedRecords.array_write,BinaryNaturalView.encode_value,Array.toArray_toList]

theorem replace_work {A : Type} (copy : A → A × Nat) (records : Array A) (item : A)
    {index space perRecord : Nat} (exactCopy : ∀ item, (copy item).1 = item)
    (each : ∀ item ∈ records.toList, (copy item).2 ≤ perRecord) (new : (copy item).2 ≤ perRecord)
    (bounds : index ≤ space) (extent : records.size ≤ space) :
    (replace copy records index item).2 ≤ snapshotBudget space perRecord+indexBudget space+perRecord := by
  have prepared := (BitRecordCopies.snapshot_work copy records.toList each).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa only [Array.length_toList] using extent)) 1)
  have encoding := (BinaryNaturalView.encode_paid index).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size bounds) 1) 2))
  have scanned := (BitIndexedRecords.natural_write records bounds item).2.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right extent 1))
  unfold replace snapshotBudget indexBudget BitIndexedRecords.scanBound
  simp only [BitRecordCopies.snapshot_value copy records.toList exactCopy,exactCopy,
    BinaryNaturalView.encode_bits]
  have paid := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add prepared encoding) new) scanned
  exact paid.trans_eq (by omega)

end DirectedFlowCutGap.BitRecordSequences
