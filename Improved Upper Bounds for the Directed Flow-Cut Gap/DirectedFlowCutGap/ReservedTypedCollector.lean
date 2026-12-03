import DirectedFlowCutGap.CachedCopiedDispatch
import DirectedFlowCutGap.CanonicalCompactionGate

/-! Use the typed copying collector and its layout validator when collection
is requested, with a per-collection reservation for the previous ledger. -/
namespace DirectedFlowCutGap.ReservedTypedCollector

open DispatchCore CheckedCompactionLayout CheckedCompactDispatch

private def extent {slots : Nat} (threshold : Nat) (state : State slots) : Nat :=
  max slots (max threshold state.heap.size)

def prepare {slots : Nat} (threshold : Nat) (state : State slots) : State slots × Nat :=
  let gate := CanonicalCompactionGate.evaluate state.heap.size threshold
  if gate.1 then (state, gate.2+1)
  else
    (CheckedCompactionLayout.prepare (propose threshold 0) state,
      CheckedCopiedPrepare.budget (extent threshold state) state.stack.length slots)

theorem prepare_value {slots : Nat} (threshold ticks : Nat) (state : State slots) :
    (prepare threshold state).1 = CheckedCompactionLayout.prepare (propose threshold ticks) state := by
  unfold prepare
  rw [CanonicalCompactionGate.evaluate_eq]
  by_cases below : state.heap.size < threshold
  · simp [lessNatural_value,below,CheckedCompactionLayout.prepare,propose]
  · simp only [lessNatural_value,decide_eq_true_eq,below,ite_false]
    rfl

theorem prepare_covers {slots : Nat} (threshold : Nat) (state : State slots)
    (safe : CheckedDispatchWidths.Safe state) :
    (CheckedCopiedPrepare.prepareCopied threshold state).2 ≤ (prepare threshold state).2 := by
  unfold prepare
  rw [CanonicalCompactionGate.evaluate_eq]
  cases below : (lessNatural state.heap.size threshold).1
  · simp only [below,Bool.false_eq_true,ite_false]
    apply CheckedCopiedPrepare.prepareCopied_work safe
    · exact le_max_left _ _
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact le_rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
  · simp [below,CheckedCopiedPrepare.prepareCopied]

theorem budget_mono {small large shallow deep slots : Nat}
    (space : small ≤ large) (frames : shallow ≤ deep) :
    CheckedCopiedPrepare.budget small shallow slots ≤ CheckedCopiedPrepare.budget large deep slots := by
  unfold CheckedCopiedPrepare.budget
  have collector := copiedCollectorBudget_mono space frames space
    (Nat.add_le_add_right space 1) (Nat.add_le_add_right space slots)
  have validator := copiedValidationBudget_mono space frames space
  gcongr

theorem prepare_work {slots threshold space frames : Nat} {state : State slots}
    (control : slots ≤ space) (heap : state.heap.size ≤ space)
    (depth : state.stack.length ≤ frames) (gate : threshold ≤ space) :
    (prepare threshold state).2 ≤ CheckedCopiedPrepare.budget space frames slots := by
  unfold prepare
  rw [CanonicalCompactionGate.evaluate_eq]
  cases below : (lessNatural state.heap.size threshold).1
  · simp only [below,Bool.false_eq_true,ite_false]
    exact budget_mono (max_le control (max_le gate heap)) depth
  · simp only [below,ite_true]
    have width : space.size ≤ space := Nat.size_le.mpr space.lt_two_pow_self
    have cmp := (lessNatural_work heap gate).trans
      (show comparisonWork space.size ≤ 32*(space+1)^2+16*(space+1) by
        unfold comparisonWork
        gcongr)
    unfold CheckedCopiedPrepare.budget
    omega

def phases {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat) :
    MeasuredMemoryDriver.Phases table threshold :=
  { CopiedMemoryDispatch.phases table threshold with
    prepare := prepare threshold
    prepareValue := fun state ticks => prepare_value threshold ticks state
    prepareWork := fun _ _ control heap stack gate => prepare_work control heap stack gate }

def run {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) : Run slots × Nat :=
  MeasuredMemoryDriver.runWith table (fun installed => phases installed threshold) fuel pc source

theorem run_value {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) :
    (run table threshold fuel pc source).1 = (CopiedMemoryDispatch.run table threshold fuel pc source).1 :=
  (MeasuredMemoryDriver.runWith_value table _ fuel pc source).trans
    (CopiedMemoryDispatch.run_value table threshold fuel pc source).symm

theorem run_paid {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel (pc : Fin slots) source,
      (run table threshold fuel pc source).2 ≤ p.eval fuel := by
  let installation := BitRecordSequences.snapshotBudget slots (BitProgramTable.recordBudget slots.size)
  let extent : Polynomial Nat := Polynomial.X+Polynomial.C (slots+threshold)
  let fetch := BitProgramTable.fetchBudget slots
  refine ⟨Polynomial.C installation+Polynomial.X*CopiedMemoryDispatch.stepWork extent Polynomial.X
    (Polynomial.C slots) (Polynomial.C fetch),?_⟩
  intro fuel pc source
  let space := fuel+slots+threshold
  have paid := MeasuredMemoryDriver.runWith_work table
    (fun installed => phases installed threshold) fuel pc source positive
  have exactBudget : MeasuredMemoryDriver.stepBudget (phases table threshold) space fuel ≤
      CopiedMemoryDispatch.stepWork space fuel slots fetch :=
    Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_right (BitCopiedDispatch.instructionBudget_le space) _) _) _
  have bound := paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left fuel exactBudget) installation)
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    run,CopiedMemoryDispatch.stepWork_eval,extent,space,Nat.add_assoc] using bound

end DirectedFlowCutGap.ReservedTypedCollector
