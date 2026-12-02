import DirectedFlowCutGap.UniversalEdgeBudgetProfile

open DirectedFlowCutGap
open scoped NNRat

def main : IO Unit := do
  let profile : Vector (Option RationalStrictBudget.Threshold) 3 :=
    #v[some ⟨1, true⟩, some ⟨9/4, true⟩, some ⟨9/4, true⟩]
  let precision := UniversalEdgeBudgetProfile.choosePrecision (n := 4) profile 2
  let scaled : ℚ≥0 := (((precision : ℚ≥0) + 1) / (precision : ℚ≥0)) * 2
  unless precision == 9 && scaled < 9/4 &&
      UniversalEdgeBudgetProfile.choosePrecision (n := 4) profile (3/4) == 1 do
    throw (IO.userError "the adaptive precision did not leave strict slack before the next cutover")
  IO.println "PASS adaptive precision nine stays strictly below the supplied cutover, below-unit budget uses one"
