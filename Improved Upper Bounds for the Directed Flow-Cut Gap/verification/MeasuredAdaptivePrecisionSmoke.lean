import DirectedFlowCutGap.MeasuredAdaptivePrecision
open DirectedFlowCutGap RawNonnegativeRational
open scoped NNRat

def main : IO Unit := do
  let profile : Vector (Option RationalStrictBudget.Threshold) 3 :=
    #v[some ⟨1,true⟩, some ⟨9/4,true⟩, some ⟨9/4,true⟩]
  let packed := MeasuredEdgeBudgetLookup.pack profile
  let input := Code.ofNNRat 2
  let chosen := MeasuredAdaptivePrecision.choose (n := 4) packed input
  unless chosen.1 == 9 && chosen.1 == UniversalEdgeBudgetProfile.choosePrecision (n := 4) profile input.value &&
      0 < chosen.2 && chosen.2 ≤ MeasuredAdaptivePrecision.chargeBudget 4 4 do
    throw (IO.userError "the packed precision did not match the reference value and ledger")
  unless (MeasuredAdaptivePrecision.choose (n := 4) packed (Code.ofNNRat (3/4))).1 == 1 do
    throw (IO.userError "the packed precision failed the below-unit branch")
  let negative : Vector (Option RationalStrictBudget.Threshold) 3 := #v[none,none,some ⟨-1,false⟩]
  unless (MeasuredAdaptivePrecision.choose (n := 4) (MeasuredEdgeBudgetLookup.pack negative) input).1 == 1 do
    throw (IO.userError "a negative packed threshold changed the total precision value")
  IO.println s!"PASS packed adaptive precision nine, below-unit and negative boundary cases, charge {chosen.2}"
