import DirectedFlowCutGap.RationalHalfConflictFactor

open DirectedFlowCutGap
open ConflictParity (Pair accepts acceptsWithClosureWork closureWorkBudget)

private def odd : Finset (Pair 3) := {(0,1), (1,2), (2,0)}
private def even : Finset (Pair 4) := {(0,1), (1,2), (2,3), (3,0)}
private def isolated : Finset (Pair 3) := ∅

private def check {n : ℕ} (label : String) (pairs : Finset (Pair n)) (expected : Bool) : IO Unit := do
  let result := acceptsWithClosureWork pairs
  unless result.1 == expected && result.1 == accepts pairs && decide (result.2 ≤ closureWorkBudget n) do
    throw (IO.userError s!"{label} did not preserve the parity decision or exceeded the closure budget")
  IO.println s!"PASS {label}, accepted {result.1}, recorded closure work {result.2}"

def main : IO Unit := do
  check "odd conflict cycle" odd false
  check "even conflict cycle" even true
  check "isolated conflict vertices" isolated true
