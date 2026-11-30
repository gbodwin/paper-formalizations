import DirectedFlowCutGap.AddressedSurvivorMatrix

open DirectedFlowCutGap RetainedGridState

def main : IO Unit := do
  let source : PairFlags 9 := Vector.ofFn fun s => Vector.ofFn fun t => s.val+1 == t.val || s.val == t.val+2
  let labels : Vector (Fin 9) 8 := #v[0,1,2,3,4,2,5,7]
  let expected := (MeasuredSurvivorMatrix.run source labels).1
  let reached := AddressedSurvivorMatrix.runReusingPack source labels
  let retained := AddressedSurvivorMatrix.run source labels
  unless reached.1 == some expected && retained.1 == some expected &&
    0 < reached.2 && reached.2 < retained.2 do
    throw (IO.userError "the reused heap changed the repeated parent cells or failed to reduce the recorded charge")
  IO.println "PASS one immutable packed matrix returns all 64 ordered cells at lower recorded charge"
  let empty := AddressedSurvivorMatrix.runReusingPack source (#v[] : Vector (Fin 9) 0)
  unless empty.1 == some #v[] && 0 < empty.2 do
    throw (IO.userError "empty selection changed its shape or missed setup work")
  IO.println "PASS the empty selection retains exact dimensions and setup charge"
