import DirectedFlowCutGap.MinimalInventoryPruning

open DirectedFlowCutGap

def main : IO Unit := do
  let pool := [0,1,2,3,4,5]
  let check := fun X : Finset Nat => decide ((1 ∈ X ∧ 3 ∈ X) ∨ (2 ∈ X ∧ 5 ∈ X))
  let keep := fun X : Finset Nat => decide (X = {1,3} ∨ X = {2,5})
  let reached := MinimalInventoryPruning.visit check keep ∅ pool false true
  let brute := (pool.reverse.sublists.map List.toFinset).filter keep
  unless reached == brute && reached.length == 2 do
    throw (IO.userError "feasible prefix pruning changed the minimal cut order")
  IO.println "PASS minimal-prefix pruning preserves two ordered overlapping-search targets"
