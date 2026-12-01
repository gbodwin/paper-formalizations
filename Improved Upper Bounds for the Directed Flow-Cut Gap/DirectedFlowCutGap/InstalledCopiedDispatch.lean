import DirectedFlowCutGap.BitCopiedDispatch
import DirectedFlowCutGap.BitProgramTable

/-! Combine the copied opcode body with the copied table access. -/
namespace DirectedFlowCutGap.InstalledCopiedDispatch

open DispatchCore

def step {slots : Nat} (table : Vector (Instruction slots) slots) (state : State slots) :
    Step slots × Nat :=
  let selected := BitProgramTable.fetch table state.pc
  let executed := BitCopiedDispatch.execute state selected.1
  (executed.1,executed.2+selected.2)

theorem step_value {slots : Nat} (table : Vector (Instruction slots) slots) (state : State slots) :
    (step table state).1 = DispatchCore.step table.get state := by
  simp only [step,BitProgramTable.fetch_value,BitCopiedDispatch.execute_value]
  rfl

theorem step_work {slots space : Nat} (table : Vector (Instruction slots) slots) (state : State slots)
    (control : slots ≤ space) (heap : state.heap.size ≤ space)
    (fits : CheckedDispatchWidths.Fits space state) :
    (step table state).2 ≤ BitCopiedDispatch.instructionBudget space+BitProgramTable.fetchBudget slots :=
  Nat.add_le_add (BitCopiedDispatch.execute_work state _ control heap fits)
    (BitProgramTable.fetch_work table state.pc)

end DirectedFlowCutGap.InstalledCopiedDispatch
