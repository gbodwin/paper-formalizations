import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap
open scoped NNRat

def main : IO Unit := do
  unless RationalUniversalEdgeFactor.compute 2 (3/2) == 1 &&
      RationalUniversalEdgeFactor.compute 5 1 == 1 do
    throw (IO.userError "the exact boundary evaluator changed a positive factor")
  IO.println "PASS the exact boundary evaluator gives factor one for two vertices and for total weight one"
  unless RationalUniversalEdgeFactor.compute 3 (1/3) == 0 &&
      RationalUniversalEdgeFactor.compute 1 (3/2) == 0 do
    throw (IO.userError "the exact boundary evaluator changed a zero factor")
  IO.println "PASS the exact boundary evaluator gives factor zero below total weight one and with one vertex"
