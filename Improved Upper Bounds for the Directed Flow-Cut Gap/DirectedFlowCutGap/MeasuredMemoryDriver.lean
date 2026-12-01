import DirectedFlowCutGap.BitProgramTable
import DirectedFlowCutGap.CheckedDispatchWidths

/-! A metered driver composes implementations of the preparation and
instruction phases through their exact state and work contracts. -/
namespace DirectedFlowCutGap.MeasuredMemoryDriver

open DispatchCore CheckedCompactionLayout CheckedCompactDispatch

structure Phases {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat) where
  prepare : State slots → State slots × Nat
  instruction : State slots → Step slots × Nat
  prepareValue : ∀ state ticks,
    (prepare state).1 = CheckedCompactionLayout.prepare (propose threshold ticks) state
  instructionValue : ∀ state, (instruction state).1 = DispatchCore.step table.get state
  setupBudget : Nat → Nat → Nat
  instructionBudget : Nat → Nat
  prepareWork : ∀ {space frames : Nat} (state : State slots), CheckedDispatchWidths.Safe state →
    slots ≤ space → state.heap.size ≤ space → state.stack.length ≤ frames → threshold ≤ space →
    (prepare state).2 ≤ setupBudget space frames
  instructionWork : ∀ {space : Nat} (state : State slots), slots ≤ space → state.heap.size ≤ space →
    CheckedDispatchWidths.Fits space state → (instruction state).2 ≤ instructionBudget space

private def addEvent (item : Option Event) (seen : List Event) : List Event :=
  match item with | none => seen | some event => event::seen

def drive {slots threshold : Nat} {table : Vector (Instruction slots) slots} (phases : Phases table threshold) :
    Nat → State slots → List Event → Nat → Nat → Run slots × Nat
  | 0,state,seen,steps,paid => (⟨state,.fuel,seen,steps⟩,paid)
  | fuel+1,state,seen,steps,paid =>
    let prepared := phases.prepare state
    let attempt := phases.instruction prepared.1
    let due := paid+prepared.2+attempt.2+1
    match attempt.1 with
    | .finished reason final => (⟨final,reason,seen,steps⟩,due)
    | .advanced next item => drive phases fuel next (addEvent item seen) (steps+1) due

theorem drive_value {slots threshold : Nat} {table : Vector (Instruction slots) slots}
    (phases : Phases table threshold) (fuel : Nat) (state : State slots)
    (seen : List Event) (steps paid : Nat) :
    (drive phases fuel state seen steps paid).1 =
      CheckedCompactionLayout.drive table.get (propose threshold) fuel state seen steps := by
  induction fuel generalizing state seen steps paid with
  | zero => rfl
  | succ fuel ih =>
    simp only [drive,CheckedCompactionLayout.drive,phases.instructionValue,phases.prepareValue state steps]
    cases observed : DispatchCore.step table.get
        (CheckedCompactionLayout.prepare (propose threshold steps) state) with
    | finished reason final => rfl
    | advanced next event =>
      cases event with
      | none => exact ih next seen (steps+1) _
      | some item => exact ih next (item::seen) (steps+1) _

def stepBudget {slots threshold : Nat} {table : Vector (Instruction slots) slots}
    (phases : Phases table threshold) (space frames : Nat) : Nat :=
  phases.setupBudget space frames+phases.instructionBudget space+1

theorem drive_work {slots threshold fuel space frames : Nat} {table : Vector (Instruction slots) slots}
    (phases : Phases table threshold) (state : State slots) (seen : List Event) (ticks paid : Nat)
    (positive : 0 < threshold) (safe : CheckedDispatchWidths.Safe state)
    (control : slots ≤ space) (gate : threshold ≤ space)
    (heap : state.heap.size+fuel ≤ space) (stack : state.stack.length+fuel ≤ frames) :
    (drive phases fuel state seen ticks paid).2 ≤ paid+fuel*stepBudget phases space frames := by
  induction fuel generalizing state seen ticks paid with
  | zero => simp only [drive,Nat.zero_mul,Nat.add_zero,Nat.le_refl]
  | succ fuel ih =>
    let ready := CheckedCompactionLayout.prepare (propose threshold ticks) state
    let measured := phases.prepare state
    let attempted := phases.instruction ready
    let dues := paid+measured.2+attempted.2+1
    have equalReady : measured.1 = ready := phases.prepareValue state ticks
    have readyFit : CheckedDispatchWidths.Safe ready := CheckedDispatchWidths.prepare_safe positive ticks safe
    have readyHeap : ready.heap.size ≤ state.heap.size :=
      CheckedCompactFootprint.prepare_does_not_grow threshold ticks state
    have readyStack : ready.stack.length = state.stack.length :=
      CheckedCompactFootprint.prepare_frames (propose threshold ticks) state
    have heapSpace : ready.heap.size ≤ space := by omega
    have setupFee := phases.prepareWork state safe control
      (by omega : state.heap.size ≤ space) (by omega : state.stack.length ≤ frames) gate
    have operationFee := phases.instructionWork ready control heapSpace (CheckedDispatchWidths.fitted readyFit heapSpace)
    have onestep : dues ≤ paid+stepBudget phases space frames := by
      unfold dues stepBudget
      change measured.2 ≤ _ at setupFee
      change attempted.2 ≤ _ at operationFee
      omega
    have grew := DispatchHeapBound.step_size table.get ready
    have pushed := CheckedCompactFootprint.step_stack table.get ready
    have equivalent : attempted.1 = DispatchCore.step table.get ready := phases.instructionValue ready
    change (match (phases.instruction measured.1).1 with
        | .finished reason final => ((⟨final,reason,seen,ticks⟩ : Run slots),
            paid+measured.2+(phases.instruction measured.1).2+1)
        | .advanced next item => drive phases fuel next (addEvent item seen) (ticks+1)
            (paid+measured.2+(phases.instruction measured.1).2+1)).2 ≤ _
    rw [equalReady, ← show attempted = phases.instruction ready from rfl,equivalent,Nat.succ_mul]
    cases stopped : DispatchCore.step table.get ready with
    | finished reason final =>
      change dues ≤ _
      omega
    | advanced next event =>
      have safeNext := CheckedDispatchWidths.advance_safe table.get readyFit stopped
      rw [stopped] at grew pushed
      change next.heap.size ≤ ready.heap.size+1 at grew
      change next.stack.length ≤ ready.stack.length+1 at pushed
      have remaining := ih next (addEvent event seen) (ticks+1) dues safeNext (by omega) (by omega)
      exact remaining.trans (by omega)

def runWith {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (implementation : (installed : Vector (Instruction slots) slots) → Phases installed threshold)
    (fuel : Nat) (pc : Fin slots) (source : List Bool) : Run slots × Nat :=
  let installed := BitProgramTable.install table
  drive (implementation installed.1) fuel (initial pc source) [] 0 installed.2

theorem runWith_value {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (implementation : (installed : Vector (Instruction slots) slots) → Phases installed threshold)
    (fuel : Nat) (pc : Fin slots) (source : List Bool) :
    (runWith table implementation fuel pc source).1 =
      run table.get threshold fuel (initial pc source) := by
  simp only [runWith,BitProgramTable.install_value,drive_value,run]

theorem runWith_work {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (implementation : (installed : Vector (Instruction slots) slots) → Phases installed threshold)
    (fuel : Nat) (pc : Fin slots) (source : List Bool) (positive : 0 < threshold) :
    (runWith table implementation fuel pc source).2 ≤
      BitRecordSequences.snapshotBudget slots (BitProgramTable.recordBudget slots.size)+
       fuel*stepBudget (implementation table) (fuel+slots+threshold) fuel := by
  let space := fuel+slots+threshold
  have safe : CheckedDispatchWidths.Safe (initial pc source) :=
    Or.inl (CheckedEmptyHeapStart.initial_cold pc source)
  have heap : (initial pc source).heap.size+fuel ≤ space := by
    simp only [initial,Array.size_empty,Nat.zero_add,space]
    omega
  have stack : (initial pc source).stack.length+fuel ≤ fuel := by
    simp only [initial,List.length_nil,Nat.zero_add,Nat.le_refl]
  let installed := BitProgramTable.install table
  have work := drive_work (space := space) (implementation installed.1) (initial pc source)
    [] 0 installed.2 positive safe (by dsimp only [space]; omega)
    (by dsimp only [space]; omega) heap stack
  have same : stepBudget (implementation installed.1) space fuel =
      stepBudget (implementation table) space fuel :=
    congrArg (fun fixed => stepBudget (implementation fixed) space fuel)
      (BitProgramTable.install_value table)
  refine work.trans ?_
  rw [same]
  exact Nat.add_le_add_right (BitProgramTable.install_work table) _

end DirectedFlowCutGap.MeasuredMemoryDriver
