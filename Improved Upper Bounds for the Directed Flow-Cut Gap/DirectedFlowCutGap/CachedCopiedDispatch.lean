import DirectedFlowCutGap.IndexedReadCharge
import DirectedFlowCutGap.CopiedMemoryDispatch

/-! Reuse the installed immutable instruction records during a checked run.
The cached implementation agrees with the previous complete run and ledger. -/
namespace DirectedFlowCutGap.CachedCopiedDispatch

open DispatchCore

structure ProgramBank {slots : Nat} (table : Vector (Instruction slots) slots) where
  records : Vector (Instruction slots) slots
  paid : Nat
  records_eq : records = table
  paid_eq : paid = (BitProgramTable.install table).2

def load {slots : Nat} (table : Vector (Instruction slots) slots) : ProgramBank table :=
  let copied := BitProgramTable.install table
  ⟨copied.1,copied.2,BitProgramTable.install_value table,rfl⟩

def fetch {slots : Nat} {table : Vector (Instruction slots) slots}
    (bank : ProgramBank table) (pc : Fin slots) : Instruction slots × Nat :=
  let address := BinaryNaturalView.encode pc.val
  let observed := IndexedReadCharge.read bank.records.toArray address.1
  (observed.1.getD .halt,bank.paid+address.2+observed.2)

theorem fetch_eq {slots : Nat} {table : Vector (Instruction slots) slots}
    (bank : ProgramBank table) (pc : Fin slots) :
    fetch bank pc = BitProgramTable.fetch table pc := by
  simp only [fetch,BitProgramTable.fetch,BitRecordSequences.lookup,IndexedReadCharge.read_eq,bank.records_eq,bank.paid_eq,
    BitProgramTable.install,BitRecordCopies.snapshot_value BitProgramTable.instruction
      table.toArray.toList BitProgramTable.instruction_value]

private def prepareCache {slots : Nat} (threshold : Nat) (state ready : State slots)
    (before : CachedHeapRecords.Cache state.heap)
    (fromPreparation : ready = (CheckedCopiedPrepare.prepareCopied threshold state).1) :
    CachedHeapRecords.Cache ready.heap :=
  if below : state.heap.size < threshold then
    have kept : ready = state := by
      simp only [fromPreparation,CheckedCopiedPrepare.prepareCopied,CheckedCompactionLayout.lessNatural_value,
        decide_eq_true_eq,below,ite_true]
    (congrArg State.heap kept).symm ▸ before
  else CachedHeapRecords.load ready.heap

private def addEvent (item : Option Event) (seen : List Event) : List Event :=
  match item with | none => seen | some event => event::seen

def drive {slots : Nat} {table : Vector (Instruction slots) slots}
    (program : ProgramBank table) (threshold : Nat) :
    Nat → (state : State slots) → CachedHeapRecords.Cache state.heap → List Event → Nat → Nat → Run slots × Nat
  | 0,state,_,seen,steps,paid => (⟨state,.fuel,seen,steps⟩,paid)
  | fuel+1,state,heap,seen,steps,paid =>
    let prepared := CheckedCopiedPrepare.prepareCopied threshold state
    let cached := prepareCache threshold state prepared.1 heap rfl
    let size := prepared.1.heap.size
    let selected := fetch program prepared.1.pc
    let moved := BitCopiedDispatch.executeCached prepared.1 cached selected.1
    let due := paid+prepared.2+(moved.2+selected.2)+1
    match action : moved.1 with
    | .finished reason final => (⟨final,reason,seen,steps⟩,due)
    | .advanced next event =>
      have advanced : DispatchCore.step (fun _ => selected.1) prepared.1 = .advanced next event := by
        rw [← BitCopiedDispatch.execute_value, ← BitCopiedDispatch.executeCached_eq prepared.1 cached]
        exact action
      let updated := CachedHeapRecords.afterStep cached size next.heap rfl
        (CachedHeapRecords.advanced_heap prepared.1 selected.1 advanced)
      drive program threshold fuel next updated (addEvent event seen) (steps+1) due

theorem drive_eq {slots : Nat} {table : Vector (Instruction slots) slots}
    (program : ProgramBank table) (threshold fuel : Nat) (state : State slots)
    (heap : CachedHeapRecords.Cache state.heap) (seen : List Event) (steps paid : Nat) :
    drive program threshold fuel state heap seen steps paid =
      MeasuredMemoryDriver.drive (CopiedMemoryDispatch.phases table threshold) fuel state seen steps paid := by
  induction fuel generalizing state seen steps paid with
  | zero => rfl
  | succ fuel ih =>
    let ready := CheckedCopiedPrepare.prepareCopied threshold state
    simp only [drive,MeasuredMemoryDriver.drive,CopiedMemoryDispatch.phases,InstalledCopiedDispatch.step,
      BitCopiedDispatch.executeCached_eq,fetch_eq]
    split
    · rename_i reason final action
      have observed : (BitCopiedDispatch.execute ready.1 (BitProgramTable.fetch table ready.1.pc).1).1 =
          .finished reason final := by
        simpa only [ready,BitCopiedDispatch.executeCached_eq,fetch_eq] using action
      dsimp only [ready] at observed
      rw [observed]
    · rename_i next item action
      have observed : (BitCopiedDispatch.execute ready.1 (BitProgramTable.fetch table ready.1.pc).1).1 =
          .advanced next item := by
        simpa only [ready,BitCopiedDispatch.executeCached_eq,fetch_eq] using action
      dsimp only [ready] at observed
      rw [observed]
      cases item with
      | none => exact ih next _ seen (steps+1) _
      | some event => exact ih next _ (event::seen) (steps+1) _

def run {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) : Run slots × Nat :=
  let program := load table
  drive program threshold fuel (initial pc source) CachedHeapRecords.empty [] 0 program.paid

theorem run_eq {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) :
    run table threshold fuel pc source = CopiedMemoryDispatch.run table threshold fuel pc source := by
  unfold run
  calc
    _ = MeasuredMemoryDriver.drive (CopiedMemoryDispatch.phases table threshold)
        fuel (initial pc source) [] 0 (load table).paid :=
      drive_eq (load table) threshold fuel (initial pc source)
        (show CachedHeapRecords.Cache (initial pc source).heap from CachedHeapRecords.empty) [] 0 _
    _ = _ := by
      simp only [CopiedMemoryDispatch.run,MeasuredMemoryDriver.runWith,ProgramBank.paid_eq]
      rw [BitProgramTable.install_value]

end DirectedFlowCutGap.CachedCopiedDispatch
