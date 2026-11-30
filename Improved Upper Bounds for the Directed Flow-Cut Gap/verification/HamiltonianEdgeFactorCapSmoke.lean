import DirectedFlowCutGap.RationalUniversalEdgeFactor

open DirectedFlowCutGap.RationalUniversalEdgeFactor
open scoped NNRat

def main : IO Unit := do
  unless maxUntil 3 (fun x : ℕ => x) [1,3,7] 0 == 3 do
    throw (IO.userError "the bounded maximum visited the tail after the ceiling")
  IO.println "PASS the bounded maximum stops at its ceiling before a synthetic sentinel"
  unless maxUntil 3 (fun x : ℕ => x) [1,2,1] 0 == 2 &&
      maxUntil 3 (fun x : ℕ => x) [] 1 == 1 do
    throw (IO.userError "the below-ceiling or empty bounded maximum changed")
  IO.println "PASS the bounded maximum returns the full below-ceiling maximum and the empty seed"
  let justAbove : ℚ≥0 := 1+1/(2^80 : ℚ≥0)
  unless compute 4 (1/2) == 0 && compute 4 1 == 1 &&
      compute 4 justAbove == 2 && compute 4 (2^90) == 2 do
    throw (IO.userError "four-vertex exact factor boundaries changed")
  IO.println "PASS compiled four-vertex boundary values remain exact"
