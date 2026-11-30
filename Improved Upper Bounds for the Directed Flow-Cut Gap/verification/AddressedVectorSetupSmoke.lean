import DirectedFlowCutGap.AddressedVectorSetup

open DirectedFlowCutGap BinaryArithmetic

def main : IO Unit := do
  let base : Bits := (41 : ℕ).bits++[false,false]
  let source : Bits := [true,false,true,true]
  let data : Vector Bits 3 := #v[[false],[],[true,false,false]]
  let some result := AddressedVectorSetup.gather base data [2,1,0,2] source |
    throw (IO.userError "the packed vector could not be read")
  unless result.words==[[true,false,false],[],[false],[true,false,false]] &&
      result.state.source==source && result.operations>0 do
    throw (IO.userError "packing and reading changed a stored word or the entering source")
  IO.println "PASS packing and reading a contiguous addressed vector returns exact words, padding, repeated entries and source"
  let empty : Vector Bits 0 := #v[]
  let some result := AddressedVectorSetup.gather base empty [] source |
    throw (IO.userError "packing an empty vector failed")
  unless result.words.isEmpty && result.state.source==source && result.operations>0 do
    throw (IO.userError "the empty packed vector changed its words or source")
  IO.println "PASS packing and reading an empty addressed vector leaves the source intact"
