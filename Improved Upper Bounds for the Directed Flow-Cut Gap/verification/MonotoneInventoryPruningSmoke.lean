import DirectedFlowCutGap.MonotoneInventoryPruning

open DirectedFlowCutGap

def main : IO Unit := do
  let pool := [0,1,2,3,4,5]
  let check := fun X : Finset Nat => decide (1 ∈ X ∧ 3 ∈ X)
  let reached := MonotoneInventoryPruning.run check ∅ pool
  let brute := (pool.reverse.sublists.map List.toFinset).filter check
  unless reached.1 == brute && reached.1.length == 16 && reached.2 < 64 do
    throw (IO.userError "branch pruning changed the ordered feasible subsets or failed to skip an impossible subtree")
  IO.println s!"PASS pruning preserves 16 ordered subsets with {reached.2} feasibility queries"
  let blocked := MonotoneInventoryPruning.run (fun X : Finset Nat => decide (7 ∈ X)) ∅ pool
  unless blocked.1.isEmpty && blocked.2 == 1 do
    throw (IO.userError "a rejected maximum completion did not stop at the root")
  IO.println "PASS an impossible completion prunes all subsets after one query"
