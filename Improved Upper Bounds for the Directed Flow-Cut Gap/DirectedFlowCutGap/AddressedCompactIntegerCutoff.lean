import DirectedFlowCutGap.AddressedIntegerCutoff
import DirectedFlowCutGap.AddressedCompactPackedResources

/-! Use the compact hard round on the original integer cutoff's hard branch.
The existing encoded gate and the other output branches are shared. -/
namespace DirectedFlowCutGap.AddressedCompactIntegerCutoff

open BinaryArithmetic RetainedGridState Polynomial
open PhysicalIntegerRounding (Result)
open PhysicalCoverAccess (Read)
open AddressedCompactPackedRounding (hard hard_value)
open AddressedCompactPackedResources (hardBudget hard_budget_polynomial hard_paid)

def runBinary {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) : Read (Result n × ℕ) :=
  AddressedIntegerCutoff.runBinaryWith hard T adj L tape

def budget (n L T : ℕ) : ℕ := AddressedIntegerCutoff.budgetFor hardBudget n L T

theorem result_paid {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) {out : Result n × ℕ}
    (reached : (runBinary T adj L tape).1=some out) : out.1.paid+out.2 ≤ (runBinary T adj L tape).2 :=
  AddressedIntegerCutoff.resultWith_paid hard T adj L tape reached

theorem binary_value {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) :
    (runBinary T adj L tape).1.map AddressedIntegerCutoff.observe =
      (GuardedCutoffWork.runBinary T adj L tape).1.map AddressedIntegerCutoff.observe :=
  AddressedIntegerCutoff.binaryWith_value hard (fun T adj L positive tape =>
    (hard_value T adj L positive tape).trans (AddressedPackedRounding.hard_value T adj L positive tape)) T adj L tape

theorem budget_polynomial : ∃ p : Polynomial ℕ, ∀ n L T, budget n L T ≤ p.eval (n+T) :=
  AddressedIntegerCutoff.budgetFor_polynomial _ hard_budget_polynomial

theorem binary_paid {n T L B : ℕ} (adj : PairFlags n) (tape : Bits) (level : L.size ≤ B) :
    (runBinary T adj L tape).2 ≤ budget n L T+BinaryIntegerCutoff.budget n B :=
  AddressedIntegerCutoff.binaryWith_paid hard _ hard_paid adj tape level

end DirectedFlowCutGap.AddressedCompactIntegerCutoff
