import DirectedFlowCutGap.AddressedSharedPairedWires

open DirectedFlowCutGap BinaryArithmetic

private def verifyVertex (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let source := PhysicalSourceDispatch.input D
  let old := AddressedPairedVertex.run 0 source tape
  let new := AddressedSharedPairedWires.vertex 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := new.1 | throw (IO.userError "shared vertex wire returned no cut")
  unless n==0 && mask.toList.isEmpty && suffix==tape && old.1.isSome && new.2<old.2 do
    throw (IO.userError "shared vertex plan changed the empty cut or did not avoid repeated preparation")
  IO.println "PASS paired vertex modes reuse one prepared plan and return the empty cut with less recorded work"

private def verifyEdge (tape : Bits) : IO Unit := do
  let D : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let source := EncodedEdgeInput.encode D
  let old := AddressedPairedEdge.run 0 source tape
  let new := AddressedSharedPairedWires.edge 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := new.1 | throw (IO.userError "shared edge wire returned no cut")
  unless n==0 && mask.toList.isEmpty && suffix==tape && old.1.isSome && new.2<old.2 do
    throw (IO.userError "shared edge plan changed the empty cut or did not avoid repeated preparation")
  IO.println "PASS paired edge modes reuse one prepared plan and return the empty cut with less recorded work"

def main : IO Unit := do
  let tape : Bits := [true,false,true]
  verifyVertex tape
  verifyEdge tape
  let source := [true]
  let v := AddressedSharedPairedWires.vertex 0 source tape
  let e := AddressedSharedPairedWires.edge 0 source tape
  unless v.1.isNone && e.1.isNone && v.2>0 && e.2>0 &&
      v.2==(AddressedPairedVertex.run 0 source tape).2 && e.2==(AddressedPairedEdge.run 0 source tape).2 do
    throw (IO.userError "shared plan lost literal framing work on truncation")
  IO.println "PASS both shared paired wires retain the exact original work on truncated source"
