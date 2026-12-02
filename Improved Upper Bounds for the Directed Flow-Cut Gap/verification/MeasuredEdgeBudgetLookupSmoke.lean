import DirectedFlowCutGap.MeasuredEdgeBudgetLookup

open DirectedFlowCutGap RawNonnegativeRational
open scoped NNRat

def main : IO Unit := do
  let table : Vector (Option RationalStrictBudget.Threshold) 3 := #v[some ⟨1, true⟩, some ⟨3/2, false⟩, none]
  let packed := MeasuredEdgeBudgetLookup.pack table
  let atUnit := MeasuredEdgeBudgetLookup.lookup packed (Code.ofNat 1)
  let atMiddle := MeasuredEdgeBudgetLookup.lookup packed (Code.ofNNRat (3/2))
  let afterMiddle := MeasuredEdgeBudgetLookup.lookup packed (Code.ofNat 2)
  unless atUnit.1 == 1 && atMiddle.1 == 1 && afterMiddle.1 == 2 &&
      (atUnit.2 + atMiddle.2 + afterMiddle.2) ≤ 3 * (1 + 3 * (BinaryRawRational.budget 8 + 3)) do
    throw (IO.userError "the charged query changed an exact endpoint or exceeded its recorded bound")
  IO.println "PASS charged lookup with a closed endpoint, an open endpoint and an unreachable factor"
