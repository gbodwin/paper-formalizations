import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap RationalUniversalEdgeFactor
open scoped NNRat

def main : IO Unit := do
  unless halfCappedBudget 5 (100 : ℚ≥0) == 10 && halfCappedBudget 6 (100 : ℚ≥0) == 15 do
    throw (IO.userError "the exact-factor input budget did not cap at half the nonloop arc count")
  IO.println "PASS half nonloop budget caps on five and six vertices"
  unless halfCappedBudget 5 (3/2 : ℚ≥0) == 3/2 && halfCappedBudget 5 (10 : ℚ≥0) == 10 do
    throw (IO.userError "the cap changed a budget already within the supported range")
  IO.println "PASS the half budget cap preserves smaller and exact-boundary rational inputs"
  unless compute 4 (100 : ℚ≥0) == 2 && compute 3 (3/2 : ℚ≥0) == 2 do
    throw (IO.userError "the closed four- or three-vertex factors changed")
  IO.println "PASS closed small-vertex exact factors remain unchanged"
