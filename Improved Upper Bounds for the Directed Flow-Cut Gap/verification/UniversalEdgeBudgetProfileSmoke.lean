import DirectedFlowCutGap.UniversalEdgeBudgetProfile

open DirectedFlowCutGap
open scoped NNRat

def main : IO Unit := do
  let unitTable : Vector (Option RationalStrictBudget.Threshold) (2 - 1) := #v[some ⟨1, true⟩]
  let openTable : Vector (Option RationalStrictBudget.Threshold) (2 - 1) := #v[some ⟨1, false⟩]
  unless UniversalEdgeBudgetProfile.lookup (n := 2) unitTable (3/4) == 0 &&
      UniversalEdgeBudgetProfile.lookup (n := 2) unitTable 1 == 1 &&
      UniversalEdgeBudgetProfile.lookup (n := 2) openTable 1 == 0 &&
      UniversalEdgeBudgetProfile.lookup (n := 2) openTable (3/2) == 1 &&
      UniversalEdgeBudgetProfile.lookup (UniversalEdgeBudgetProfile.build 1) 20 == 0 do
    throw (IO.userError "the exact lookup mishandled an open, closed or empty cutover table")
  IO.println "PASS precomputed exact lookup at both endpoint conventions and empty dimension"
