import DirectedFlowCutGap.FastCopiedRecordCharges
import DirectedFlowCutGap.FusedRecordCopies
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

private structure Prepared (slots : Nat) where
  state : State slots
  charge : Nat
  cache : CachedHeapRecords.Cache state.heap

private def prepare {slots : Nat} (threshold : Nat) (state : State slots)
    (before : CachedHeapRecords.Cache state.heap) : Prepared slots :=
  let gate := CheckedCompactionLayout.lessNatural state.heap.size threshold
  if gate.1 then ⟨state,gate.2+1,before⟩
  else
    let ready := CheckedCopiedPrepare.prepareCopied threshold state
    ⟨ready.1,ready.2,CachedHeapRecords.load ready.1.heap⟩

private theorem prepare_eq {slots : Nat} (threshold : Nat) (state : State slots)
    (before : CachedHeapRecords.Cache state.heap) :
    let ready := prepare threshold state before
    (ready.state,ready.charge) = CheckedCopiedPrepare.prepareCopied threshold state := by
  by_cases below : (CheckedCompactionLayout.lessNatural state.heap.size threshold).1 = true
  · simp [prepare, CheckedCopiedPrepare.prepareCopied, below]
  · simp [prepare, below]

private def addEvent (item : Option Event) (seen : List Event) : List Event :=
  match item with | none => seen | some event => event::seen

def drive {slots : Nat} {table : Vector (Instruction slots) slots}
    (program : ProgramBank table) (threshold : Nat) :
    Nat → (state : State slots) → CachedHeapRecords.Cache state.heap → List Event → Nat → Nat → Run slots × Nat
  | 0,state,_,seen,steps,paid => (⟨state,.fuel,seen,steps⟩,paid)
  | fuel+1,state,heap,seen,steps,paid =>
    let ⟨ready,prepFee,cached⟩ := prepare threshold state heap
    let selected := fetch program ready.pc
    let moved := BitCopiedDispatch.executeCached ready cached selected.1
    let due := paid+prepFee+(moved.2+selected.2)+1
    match action : moved.1 with
    | .finished reason final => (⟨final,reason,seen,steps⟩,due)
    | .advanced next event =>
      have advanced : DispatchCore.step (fun _ => selected.1) ready = .advanced next event := by
        rw [← BitCopiedDispatch.execute_value, ← BitCopiedDispatch.executeCached_eq ready cached]
        exact action
      let updated := CachedHeapRecords.afterInstruction cached selected.1 next.heap
        (CachedHeapRecords.advanced_effect ready selected.1 advanced)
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
    have paired := prepare_eq threshold state heap
    cases didPrepare : prepare threshold state heap with
    | mk observed fee cached =>
      rw [didPrepare] at paired
      have sameState : observed = ready.1 := congrArg Prod.fst paired
      have sameCharge : fee = ready.2 := congrArg Prod.snd paired
      subst observed
      subst fee
      have readyState : (prepare threshold state heap).state = ready.1 :=
        congrArg Prod.fst (prepare_eq threshold state heap)
      simp only [drive,didPrepare,MeasuredMemoryDriver.drive,CopiedMemoryDispatch.phases,InstalledCopiedDispatch.step,
        BitCopiedDispatch.executeCached_eq,fetch_eq]
      split
      · rename_i reason final action
        have observed : (BitCopiedDispatch.execute ready.1 (BitProgramTable.fetch table ready.1.pc).1).1 =
            .finished reason final := by
          simpa only [BitCopiedDispatch.executeCached_eq,fetch_eq,readyState] using action
        dsimp only [ready] at observed
        rw [observed]
      · rename_i next item action
        have observed : (BitCopiedDispatch.execute ready.1 (BitProgramTable.fetch table ready.1.pc).1).1 =
            .advanced next item := by
          simpa only [BitCopiedDispatch.executeCached_eq,fetch_eq,readyState] using action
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
