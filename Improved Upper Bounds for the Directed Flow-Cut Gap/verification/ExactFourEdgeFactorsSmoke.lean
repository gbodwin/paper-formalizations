import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap.RationalUniversalEdgeFactor
open scoped NNRat

def main : IO Unit := do
  unless compute 4 0 == 0 && compute 4 (999999/1000000) == 0 && compute 4 1 == 1 do
    throw (IO.userError "the four-vertex exact factor changed at or below budget one")
  IO.println "PASS the four-vertex exact factor is zero below one and one at one"
  unless compute 4 (1000001/1000000) == 2 && compute 4 (5/4) == 2 && compute 4 (2^96) == 2 do
    throw (IO.userError "the four-vertex exact factor did not use the proved branch above one")
  IO.println "PASS the four-vertex evaluator returns two above one through very large rational budgets"
