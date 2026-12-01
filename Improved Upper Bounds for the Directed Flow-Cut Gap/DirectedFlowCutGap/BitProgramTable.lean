import DirectedFlowCutGap.FastCopiedRecordCharges
import DirectedFlowCutGap.BitRecordSequences
import DirectedFlowCutGap.CheckedBitInstructions

/-! A bit-copy realization of the finite instruction records used for
program installation and indexed instruction reads. -/
namespace DirectedFlowCutGap.BitProgramTable

open DispatchCore

def instruction {slots : Nat} : Instruction slots → Instruction slots × Nat
  | .halt => (.halt,1)
  | .ret source => (.ret source,2)
  | .move d src next =>
    let copied := BitRecordCopies.label next
    (.move d src copied.1,copied.2+3)
  | .make d recipe next =>
    let copied := BitRecordCopies.label next
    (.make d recipe copied.1,copied.2+5)
  | .branch src nilCase falseCase trueCase pairCase =>
    let a := BitRecordCopies.label nilCase
    let b := BitRecordCopies.label falseCase
    let c := BitRecordCopies.label trueCase
    let d := BitRecordCopies.label pairCase
    (.branch src a.1 b.1 c.1 d.1,a.2+b.2+c.2+d.2+6)
  | .field d src side next =>
    let copied := BitRecordCopies.label next
    (.field d src side copied.1,copied.2+5)
  | .call entry continuation destination =>
    let a := BitRecordCopies.label entry
    let b := BitRecordCopies.label continuation
    (.call a.1 b.1 destination,a.2+b.2+5)
  | .request d next =>
    let copied := BitRecordCopies.label next
    (.request d copied.1,copied.2+3)
  | .emit src next =>
    let copied := BitRecordCopies.label next
    (.emit src copied.1,copied.2+3)

theorem instruction_value {slots : Nat} (word : Instruction slots) : (instruction word).1 = word := by
  cases word <;> simp only [instruction,BitRecordCopies.label_value]

def recordBudget (width : Nat) : Nat := 4*BitRecordCopies.naturalBudget width+6

theorem instruction_work {slots space : Nat} (word : Instruction slots) (size : slots ≤ space) :
    (instruction word).2 ≤ recordBudget space.size := by
  have paid (pc : Fin slots) := BitRecordCopies.label_work pc size
  cases word with
  | halt | ret =>
    simp only [instruction,recordBudget]
    omega
  | move _ _ next | make _ _ next | field _ _ _ next | request _ next | emit _ next =>
    have label := paid next
    simp only [instruction,recordBudget]
    omega
  | call entry keep _ =>
    have e := paid entry
    have k := paid keep
    simp only [instruction,recordBudget]
    omega
  | branch _ a b c d =>
    have aPaid := paid a
    have bPaid := paid b
    have cPaid := paid c
    have dPaid := paid d
    simp only [instruction,recordBudget]
    omega

def install {slots : Nat} (table : Vector (Instruction slots) slots) :
    Vector (Instruction slots) slots × Nat :=
  let materialized := BitRecordCopies.snapshot instruction table.toArray.toList
  let same : materialized.1.toArray = table.toArray := by
    change (BitRecordCopies.snapshot instruction table.toArray.toList).1.toArray = table.toArray
    rw [BitRecordCopies.snapshot_value instruction table.toArray.toList instruction_value,Array.toArray_toList]
  (⟨materialized.1.toArray,by rw [same,Vector.size_toArray]⟩,materialized.2)

theorem install_value {slots : Nat} (table : Vector (Instruction slots) slots) :
    (install table).1 = table := by
  apply Vector.toArray_inj.mp
  change (BitRecordCopies.snapshot instruction table.toArray.toList).1.toArray = table.toArray
  rw [BitRecordCopies.snapshot_value instruction table.toArray.toList instruction_value,Array.toArray_toList]

theorem install_work {slots : Nat} (table : Vector (Instruction slots) slots) :
    (install table).2 ≤ BitRecordSequences.snapshotBudget slots (recordBudget slots.size) := by
  simpa only [install,BitRecordSequences.snapshotBudget,Array.length_toList,Vector.size_toArray] using
    BitRecordCopies.snapshot_work instruction table.toArray.toList (fun word _ => instruction_work word le_rfl)

def fetch {slots : Nat} (table : Vector (Instruction slots) slots) (pc : Fin slots) :
    Instruction slots × Nat :=
  let loaded := BitRecordSequences.lookup instruction table.toArray pc.val
  (loaded.1.getD .halt,loaded.2)

theorem fetch_value {slots : Nat} (table : Vector (Instruction slots) slots) (pc : Fin slots) :
    (fetch table pc).1 = table.get pc := by
  have inside : pc.val < table.toArray.size := by rw [Vector.size_toArray]; exact pc.isLt
  change (BitRecordSequences.lookup instruction table.toArray pc.val).1.getD .halt = table.get pc
  rw [BitRecordSequences.lookup_value instruction table.toArray pc.val instruction_value,
    Array.getElem?_eq_getElem inside]
  rfl

def fetchBudget (slots : Nat) : Nat :=
  BitRecordSequences.snapshotBudget slots (recordBudget slots.size)+BitRecordSequences.indexBudget slots

theorem fetch_work {slots : Nat} (table : Vector (Instruction slots) slots) (pc : Fin slots) :
    (fetch table pc).2 ≤ fetchBudget slots := by
  have inside : table.toArray.size ≤ slots := by rw [Vector.size_toArray]
  exact BitRecordSequences.lookup_work instruction table.toArray instruction_value
    (fun word _ => instruction_work word le_rfl) pc.isLt.le inside

end DirectedFlowCutGap.BitProgramTable
