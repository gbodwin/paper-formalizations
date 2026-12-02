import DirectedFlowCutGap.RationalBudgetProfile
import DirectedFlowCutGap.RationalEdgeBudgetThreshold

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let P : List (Fin 2 × Fin 2) := [(0, 1)]
  let factorZero := RationalBudgetProfile.least (RationalEdgeBudgetThreshold.entries A P 0)
  let factorOne := RationalBudgetProfile.least (RationalEdgeBudgetThreshold.entries A P 1)
  unless decide (factorZero = some ⟨1, true⟩ ∧ factorOne = none) &&
      !RationalBudgetProfile.admitsRational factorZero (3/4) &&
      RationalBudgetProfile.admitsRational factorZero 1 do
    throw (IO.userError "the one-arc graph cutover or its endpoint was incorrect")
  IO.println "PASS graph cutover at weight one with equality included, no counterprice at factor one"
