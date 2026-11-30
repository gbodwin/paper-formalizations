import DirectedFlowCutGap.AddressedSurvivorMatrix

open DirectedFlowCutGap RetainedGridState

def main : IO Unit := do
  let original : PairFlags 3 := #v[#v[false,true,true],#v[false,false,true],#v[true,false,false]]
  let labels : Vector (Fin 3) 3 := #v[2,0,2]
  let result := AddressedSurvivorMatrix.run original labels
  let some kept := result.1 | throw (IO.userError "the addressed matrix lost a stored adjacency cell")
  unless kept.toList.map Vector.toList == [[false,true,false],[true,false,true],[false,true,false]] &&
      result.2 > 0 do
    throw (IO.userError "addressed materialization changed the exact ordered adjacency")
  IO.println "PASS the addressed survivor matrix reads exact adjacency for reordered and repeated labels"
  let empty := AddressedSurvivorMatrix.run original (#v[] : Vector (Fin 3) 0)
  let some kept := empty.1 | throw (IO.userError "empty addressed matrix projection failed")
  unless kept.toList.isEmpty && empty.2>0 do
    throw (IO.userError "the addressed empty projection lost its matrix or its setup charge")
  IO.println "PASS addressed matrix assembly returns an empty projection with its setup charge"
