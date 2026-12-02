import DirectedFlowCutGap.MeasuredEdgeBudgetLookup

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let P : List (Fin 2 × Fin 2) := [(0, 1)]
  let entry := RationalBudgetProfile.least (RationalEdgeBudgetThreshold.boundedEntries A P 0)
  let b := RationalEdgeBudgetThreshold.thresholdBits 2
  match entry with
  | none => throw (IO.userError "the bounded price search discarded the one-arc cutover")
  | some threshold =>
    unless decide (threshold.value = 1) && threshold.includesEndpoint &&
        decide (threshold.value.num.natAbs ≤ 2^b ∧ threshold.value.den ≤ 2^b) do
      throw (IO.userError "the bounded price search changed the endpoint or exceeded its field bound")
  IO.println "PASS bounded price search retains the actual one-arc threshold and field bound"
