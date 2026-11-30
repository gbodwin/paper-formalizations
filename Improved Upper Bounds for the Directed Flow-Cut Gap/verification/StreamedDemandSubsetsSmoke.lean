import DirectedFlowCutGap.EdgeFactorOrderedGeneration

open DirectedFlowCutGap

def main : IO Unit := do
  let demands := List.range 7
  let visited := EdgeFactorOrderedGeneration.foldSublistsUntil
    (fun _ => false) (fun reached subset => subset::reached) demands []
  unless visited.length == 128 && visited.reverse == demands.sublists' do
    throw (IO.userError "the streamed demand subsets differ from the reference order")
  IO.println "PASS all 128 demand subsets are visited in the reference order"
  let first : Option (List ℕ) := EdgeFactorOrderedGeneration.foldSublistsUntil
    Option.isSome (fun _ subset => some subset) (List.range 200) none
  unless first == some [] do
    throw (IO.userError "the traversal continued after the first subset")
  IO.println "PASS the 200-demand traversal constructs its first subset and stops"
