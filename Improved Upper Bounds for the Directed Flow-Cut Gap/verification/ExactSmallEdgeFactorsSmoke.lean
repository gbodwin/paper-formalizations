import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap.RationalUniversalEdgeFactor
open scoped NNRat

def main : IO Unit := do
  unless compute 0 100 == 0 && compute 1 100 == 0 &&
      compute 2 (99/100) == 0 && compute 2 100 == 1 do
    throw (IO.userError "the established small-dimension formulas changed")
  IO.println "PASS the zero-, one-, and two-vertex exact formulas preserve their earlier values"
  unless compute 3 (99/100) == 0 && compute 3 1 == 1 && compute 3 (149/100) == 1 &&
      compute 3 (3/2) == 2 && compute 3 100 == 2 do
    throw (IO.userError "the three-vertex exact factor changed at a threshold")
  IO.println "PASS the three-vertex exact factor is 0 below 1, 1 up to 3/2, and 2 from 3/2"
  unless cappedBudget 5 99 == 20 && cappedBudget 5 (15/2) == 15/2 &&
      cappedBudget 3 (2^96) == 6 do
    throw (IO.userError "the exact budget cap did not preserve its input range")
  IO.println "PASS the exhaustive evaluator receives the smaller of its rational budget and the nonloop count"
