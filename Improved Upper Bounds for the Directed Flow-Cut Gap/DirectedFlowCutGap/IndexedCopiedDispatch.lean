import DirectedFlowCutGap.CachedCopiedDispatch
import DirectedFlowCutGap.CanonicalCompactionGate

/-! Dispatch the fixed instruction records through a table that caches
each slot's exact recorded fetch fee. -/
namespace DirectedFlowCutGap.IndexedCopiedDispatch

open DispatchCore

open CachedCopiedDispatch (ProgramBank load fetch fetch_eq)

private structure Prepared (slots : Nat) where
  state : State slots
  charge : Nat
  cache : CachedHeapRecords.Cache state.heap

private def prepare {slots : Nat} (threshold : Nat) (state : State slots)
    (before : CachedHeapRecords.Cache state.heap) : Prepared slots :=
  let gate := CanonicalCompactionGate.evaluate state.heap.size threshold
  if gate.1 then ⟨state,gate.2+1,before⟩
  else
    let ready := CheckedCopiedPrepare.prepareCopied threshold state
    ⟨ready.1,ready.2,CachedHeapRecords.load ready.1.heap⟩

private theorem prepare_eq {slots : Nat} (threshold : Nat) (state : State slots)
    (before : CachedHeapRecords.Cache state.heap) :
    let ready := prepare threshold state before
    (ready.state,ready.charge) = CheckedCopiedPrepare.prepareCopied threshold state := by
  by_cases below : (CheckedCompactionLayout.lessNatural state.heap.size threshold).1 = true
  · simp [prepare, CanonicalCompactionGate.evaluate_eq, CheckedCopiedPrepare.prepareCopied, below]
  · simp [prepare, CanonicalCompactionGate.evaluate_eq, below]

private def addEvent (item : Option Event) (seen : List Event) : List Event :=
  match item with | none => seen | some event => event::seen

private def driveUsing {slots : Nat}
    (read : Fin slots → Instruction slots × Nat) (threshold : Nat) :
    Nat → (state : State slots) → CachedHeapRecords.Cache state.heap → List Event → Nat → Nat → Run slots × Nat
  | 0,state,_,seen,steps,paid => (⟨state,.fuel,seen,steps⟩,paid)
  | fuel+1,state,heap,seen,steps,paid =>
    let ⟨ready,prepFee,cached⟩ := prepare threshold state heap
    let selected := read ready.pc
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
      driveUsing read threshold fuel next updated (addEvent event seen) (steps+1) due

private def drive {slots : Nat} {table : Vector (Instruction slots) slots}
    (program : ProgramBank table) (threshold fuel : Nat) (state : State slots)
    (heap : CachedHeapRecords.Cache state.heap) (seen : List Event) (steps paid : Nat) : Run slots × Nat :=
  driveUsing (fetch program) threshold fuel state heap seen steps paid

private theorem drive_eq {slots : Nat} {table : Vector (Instruction slots) slots}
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
      simp only [drive,driveUsing,didPrepare,MeasuredMemoryDriver.drive,CopiedMemoryDispatch.phases,InstalledCopiedDispatch.step,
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

private def referenceRun {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) : Run slots × Nat :=
  let program := load table
  drive program threshold fuel (initial pc source) CachedHeapRecords.empty [] 0 program.paid

private theorem referenceRun_eq {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) :
    referenceRun table threshold fuel pc source = CopiedMemoryDispatch.run table threshold fuel pc source := by
  unfold referenceRun
  calc
    _ = MeasuredMemoryDriver.drive (CopiedMemoryDispatch.phases table threshold)
        fuel (initial pc source) [] 0 (load table).paid :=
      drive_eq (load table) threshold fuel (initial pc source)
        (show CachedHeapRecords.Cache (initial pc source).heap from CachedHeapRecords.empty) [] 0 _
    _ = _ := by
      simp only [CopiedMemoryDispatch.run,MeasuredMemoryDriver.runWith,ProgramBank.paid_eq]
      rw [BitProgramTable.install_value]

private def tabulate {slots : Nat} {table : Vector (Instruction slots) slots} (program : ProgramBank table) :
    Vector (Instruction slots × Nat) slots :=
  Vector.ofFn (fetch program)

def run {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) : Run slots × Nat :=
  if fuel ≤ slots then CachedCopiedDispatch.run table threshold fuel pc source
  else
    let program := load table
    let indexed := tabulate program
    driveUsing (fun i => indexed[i.val]) threshold fuel (initial pc source)
      CachedHeapRecords.empty [] 0 program.paid

theorem run_eq {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) :
    run table threshold fuel pc source = CachedCopiedDispatch.run table threshold fuel pc source := by
  rw [run]
  split
  · rfl
  · have same : (fun i : Fin slots => (tabulate (load table))[i.val]) = fetch (load table) := by
      funext i
      simp [tabulate]
    have reference := (referenceRun_eq table threshold fuel pc source).trans
      (CachedCopiedDispatch.run_eq table threshold fuel pc source).symm
    simpa only [same, referenceRun, drive] using reference

end DirectedFlowCutGap.IndexedCopiedDispatch
