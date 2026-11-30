import DirectedFlowCutGap.AddressedCompactPackedRounding

open DirectedFlowCutGap BinaryArithmetic RetainedGridState

def main : IO Unit := do
  let tape : Bits := [true,false,true,true,false]
  let adj : PairFlags 1 := #v[#v[false]]
  let params := PhysicalIntegerRounding.boundaryWords 1 1 0
  let packed := RawGraphInputStore.prepare (GraphRelaxationRefinement.matrix adj)
    params.dimension params.level params.trials tape
  let logical := GuardedReferenceExecution.execute RawGraphControllerProgram.program 100000 packed.1 0
  let expected : Option (Flags 1 × Bits) := AddressedPackedRounding.referenceRead logical
  let some (expectedMask,expectedTape) := expected |
    throw (IO.userError "the guarded logical table did not finish on the one-vertex input")
  let actual := AddressedCompactPackedRounding.hard 0 adj 1 (by decide) tape
  let some (actualMask,actualTape) := actual.1 |
    throw (IO.userError "the complete addressed controller returned no mask")
  unless actualMask.toList == expectedMask.toList && actualTape == expectedTape &&
      actualTape == tape && actual.2 > 0 do
    throw (IO.userError "the addressed controller changed the exact logical mask or unread tape")
  IO.println "PASS the one-vertex compact hard table returns the exact logical mask and unread tape"
