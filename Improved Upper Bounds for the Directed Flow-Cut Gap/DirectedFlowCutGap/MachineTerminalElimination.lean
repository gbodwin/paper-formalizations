import DirectedFlowCutGap.MeasuredBinaryElimination
import DirectedFlowCutGap.MachineSignedRationalCompare

/-! The decision pipeline projects stored rows as before. Its last sign
check now follows the raw addressed numerator word for negative constants. -/
namespace DirectedFlowCutGap.MachineTerminalElimination

open MeasuredRationalRows (Row)
open MachineSignedRationalCompare (isNegative signBudget)
open MeasuredBinaryElimination (infeasibleWithTerminal decisionBudgetWithTerminal)

private def constants : List (Row 0) → Bool × ℕ
  | [] => (true,0)
  | row::rest =>
    let checked := isNegative row.constant
    if checked.1 then (false,checked.2)
    else
      let continued := constants rest
      (continued.1,checked.2+continued.2)

private theorem constants_value (rows : List (Row 0)) :
    (constants rows).1 = (rows.map Row.decode).all (fun r => 0 ≤ r.constant) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have test := MachineSignedRationalCompare.isNegative_value row.constant
    by_cases negative : MeasuredSignedRational.decode row.constant < 0
    · simp [constants,test.mpr negative,Row.decode,not_le_of_gt negative]
    · have flag : (isNegative row.constant).1 = false := Bool.eq_false_of_not_eq_true (negative ∘ test.mp)
      simp [constants,flag,ih,Row.decode,le_of_not_gt negative]

private theorem constants_paid (B : ℕ) (rows : List (Row 0)) (fits : ∀ r ∈ rows, r.Fits B) :
    (constants rows).2 ≤ rows.length*signBudget B := by
  induction rows with
  | nil => simp [constants]
  | cons row rest ih =>
    have charge := MachineSignedRationalCompare.isNegative_paid row.constant (fits row List.mem_cons_self).1.1
    have continued := ih (fun r inside => fits r (List.mem_cons_of_mem _ inside))
    dsimp only [constants]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

/-- Exact decision with an addressed terminal sign check and the retained
projection ledger. -/
def infeasible (n : ℕ) (rows : List (Row n)) : Bool × ℕ := infeasibleWithTerminal constants n rows

theorem infeasible_value (n : ℕ) (rows : List (Row n)) :
    (infeasible n rows).1 = (MeasuredBinaryElimination.solve n rows).1.isNone :=
  (MeasuredBinaryElimination.infeasibleWithTerminal_value constants constants_value n rows).trans
    (MeasuredBinaryElimination.infeasible_value n rows)

theorem infeasible_paid (n : ℕ) {B : ℕ} (positive : 1 ≤ B) (rows : List (Row n))
    (fits : ∀ r ∈ rows, r.Fits B) : (infeasible n rows).2 ≤ decisionBudgetWithTerminal signBudget n rows.length B :=
  MeasuredBinaryElimination.infeasibleWithTerminal_paid constants signBudget
    (fun width _ terminal fitted => constants_paid width terminal fitted) n positive rows fits

end DirectedFlowCutGap.MachineTerminalElimination
