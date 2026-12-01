import DirectedFlowCutGap.CheckedCopiedPrepare
import DirectedFlowCutGap.InstalledCopiedDispatch
import DirectedFlowCutGap.MeasuredMemoryDriver

/-! A complete checked run with charged instruction installation, binary
reads, data record copies, relocation and layout validation. -/
namespace DirectedFlowCutGap.CopiedMemoryDispatch

open DispatchCore

def phases {slots : Nat} (table : Vector (Instruction slots) slots) (threshold : Nat) :
    MeasuredMemoryDriver.Phases table threshold where
  prepare := CheckedCopiedPrepare.prepareCopied threshold
  instruction := InstalledCopiedDispatch.step table
  prepareValue := fun state ticks => CheckedCopiedPrepare.prepareCopied_value threshold ticks state
  instructionValue := InstalledCopiedDispatch.step_value table
  setupBudget := fun space frames => CheckedCopiedPrepare.budget space frames slots
  instructionBudget := fun space => BitCopiedDispatch.instructionBudget space+BitProgramTable.fetchBudget slots
  prepareWork := fun _ safe control heap stack gate =>
    CheckedCopiedPrepare.prepareCopied_work safe control heap stack gate
  instructionWork := fun state control heap safe => InstalledCopiedDispatch.step_work table state control heap safe

def run {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) : Run slots × Nat :=
  MeasuredMemoryDriver.runWith table (fun installed => phases installed threshold) fuel pc source

theorem run_value {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) :
    (run table threshold fuel pc source).1 =
      CheckedCompactDispatch.run table.get threshold fuel (initial pc source) :=
  MeasuredMemoryDriver.runWith_value table (fun installed => phases installed threshold) fuel pc source

def stepWork {R : Type*} [Semiring R] (space frames slots fetch : R) : R :=
  CheckedCopiedPrepare.budget space frames slots+
    (BitCopiedDispatch.instructionWorkBound space space+fetch)+1

theorem stepWork_eval (space frames slots fetch : Polynomial Nat) (n : Nat) :
    (stepWork space frames slots fetch).eval n =
      stepWork (space.eval n) (frames.eval n) (slots.eval n) (fetch.eval n) := by
  simp [stepWork,CheckedCopiedPrepare.budget_eval,BitCopiedDispatch.instructionWorkBound_eval]

theorem run_polynomial {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel (pc : Fin slots) source,
      (run table threshold fuel pc source).2 ≤ p.eval fuel := by
  let installation := BitRecordSequences.snapshotBudget slots (BitProgramTable.recordBudget slots.size)
  let extent : Polynomial Nat := Polynomial.X+Polynomial.C (slots+threshold)
  let fetch := BitProgramTable.fetchBudget slots
  refine ⟨Polynomial.C installation+Polynomial.X*stepWork extent Polynomial.X (Polynomial.C slots)
    (Polynomial.C fetch),?_⟩
  intro fuel pc source
  let space := fuel+slots+threshold
  have paid := MeasuredMemoryDriver.runWith_work table
    (fun installed => phases installed threshold) fuel pc source positive
  have exactBudget : MeasuredMemoryDriver.stepBudget (phases table threshold) space fuel ≤
      stepWork space fuel slots fetch :=
    Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_right (BitCopiedDispatch.instructionBudget_le space) _) _) _
  have bound := paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left fuel exactBudget) installation)
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    run,stepWork_eval,extent,space,Nat.add_assoc] using bound

end DirectedFlowCutGap.CopiedMemoryDispatch
