import DirectedFlowCutGap.AddressedVectorRead

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

def main : IO Unit := do
  let tape : Bits := [true,false,true]
  let base : Bits := (5 : ℕ).bits++[false,false]
  let first : Bits := []
  let second : Bits := [false]
  let third : Bits := [true,false,true,false]
  let reference : BinaryPayloadStore.Store :=
    ⟨(8 : ℕ).bits,[⟨(5 : ℕ).bits,first⟩,⟨(6 : ℕ).bits,second⟩,⟨(7 : ℕ).bits,third⟩]⟩
  let opened := (PreparedPayloadTrie.prepare (BinaryPayloadTrie.ofStore reference) [] tape).1
  let indices : List (Fin 3) := [2,0,2,1]
  let some reached := AddressedVectorRead.gather opened .r1 base indices |
    throw (IO.userError "the addressed vector did not reach all four stored entries")
  unless reached.words==[third,first,third,second] && reached.state.source==tape &&
      reached.state.registers.b==opened.registers.b && reached.state.heap.take opened.heap.length==opened.heap &&
      reached.operations>0 do
    throw (IO.userError "the addressed gather changed the word order, heap prefix, root or tape")
  IO.println "PASS addressed vector gather reads repeated and padded words in order and preserves the original root, heap prefix and tape"
  let missing : List (Fin 4) := [0,3]
  unless (AddressedVectorRead.gather opened .r1 base missing).isNone do
    throw (IO.userError "the addressed gather treated a missing slot as a present empty word")
  IO.println "PASS addressed vector gather distinguishes a missing slot from a present empty word"
