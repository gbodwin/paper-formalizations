import DirectedFlowCutGap.MeasuredFactorBisectionControl

open DirectedFlowCutGap.MeasuredFactorBisectionControl

private def accept (factor : ℕ) : Bool × ℕ := (decide (5 ≤ factor),factor+10)

def main : IO Unit := do
  let prior := search accept 15
  let actual := searchAddressedHalf accept 15
  unless actual.factor == 5 && actual.trials == 4 && actual.trialWork == 63 &&
      actual.factor == prior.factor && actual.trials == prior.trials && actual.trialWork == prior.trialWork &&
      prior.controlWork < actual.controlWork && actual.controlWork ≤ addressedSearchBudget 4 do
    throw (IO.userError "addressed midpoint shifting changed a reached factor trial or exceeded its budget")
  IO.println "PASS addressed midpoint shifting preserves four oracle trials and their recorded work"
