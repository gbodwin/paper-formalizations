import DirectedFlowCutGap.ReservedTypedCollector

/-! Reserve a budget for the entire checked run once. The typed execution
retains the exact terminal state and event stream of the recorded run. -/
namespace DirectedFlowCutGap.FuelReservedDispatch

open DispatchCore Polynomial

def budget (slots threshold fuel : Nat) : Nat :=
  let installation := BitRecordSequences.snapshotBudget slots (BitProgramTable.recordBudget slots.size)
  let fetch := BitProgramTable.fetchBudget slots
  let space := fuel+slots+threshold
  installation+fuel*CopiedMemoryDispatch.stepWork space fuel slots fetch

def run {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) : Run slots × Nat :=
  (CheckedCompactDispatch.run table.get threshold fuel (initial pc source),budget slots threshold fuel)

theorem run_matches {slots : Nat} (table : Vector (Instruction slots) slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) :
    (run table threshold fuel pc source).1 = (ReservedTypedCollector.run table threshold fuel pc source).1 :=
  ((ReservedTypedCollector.run_value table threshold fuel pc source).trans
    (CopiedMemoryDispatch.run_value table threshold fuel pc source)).symm

theorem covers {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (positive : 0 < threshold) (fuel : Nat) (pc : Fin slots) (source : List Bool) :
    (ReservedTypedCollector.run table threshold fuel pc source).2 ≤ (run table threshold fuel pc source).2 := by
  let space := fuel+slots+threshold
  have old := MeasuredMemoryDriver.runWith_work table
    (fun installed => ReservedTypedCollector.phases installed threshold) fuel pc source positive
  have perStep : MeasuredMemoryDriver.stepBudget (ReservedTypedCollector.phases table threshold) space fuel ≤
      CopiedMemoryDispatch.stepWork space fuel slots (BitProgramTable.fetchBudget slots) :=
    Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_right (BitCopiedDispatch.instructionBudget_le space) _) _) _
  exact old.trans (Nat.add_le_add_left (Nat.mul_le_mul_left fuel perStep) _)

noncomputable def budgetPolynomial (slots threshold : Nat) : Polynomial Nat :=
  let installation := BitRecordSequences.snapshotBudget slots (BitProgramTable.recordBudget slots.size)
  let fetch := BitProgramTable.fetchBudget slots
  let extent : Polynomial Nat := X+C (slots+threshold)
  C installation+X*CopiedMemoryDispatch.stepWork extent X (C slots) (C fetch)

theorem budget_eval (slots threshold fuel : Nat) :
    (budgetPolynomial slots threshold).eval fuel = budget slots threshold fuel := by
  simp only [budgetPolynomial,budget,eval_add,eval_mul,eval_C,eval_X,
    CopiedMemoryDispatch.stepWork_eval,Nat.add_assoc]

end DirectedFlowCutGap.FuelReservedDispatch
