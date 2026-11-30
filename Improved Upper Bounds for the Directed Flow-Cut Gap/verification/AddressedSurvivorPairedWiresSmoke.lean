import DirectedFlowCutGap.AddressedSurvivorPairedWires

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def verifyVertex (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let plan := AddressedBinaryPlan.run D
  let some (.covers rows) := plan.1 | throw (IO.userError "the measured binary vertex plan was not positive")
  unless !rows.isEmpty && plan.2 > 0 do throw (IO.userError "the vertex plan or its charge was empty")
  let found := AddressedSurvivorPairedWires.vertex 0 (PhysicalSourceDispatch.input D) tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the nonempty vertex wire returned no cut")
  unless n==3 && (mask.toList.getD 1 false) && suffix==tape && found.2>0 do
    throw (IO.userError "the vertex wire changed the necessary internal cut or unread tape")
  IO.println "PASS the measured survivor paired positive three-vertex input returns the internal cut and exact unread tape"

private def verifyEdge (tape : Bits) : IO Unit := do
  let D : EncodedEdgeInput.Input 2 := ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let found := AddressedSurvivorPairedWires.edge 0 (EncodedEdgeInput.encode D) tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the nonempty edge wire returned no cut")
  unless n==2 && mask.toList.map Vector.toList==[[false,true],[false,false]] && suffix==tape && found.2>0 do
    throw (IO.userError "the edge wire changed the cut of the original arc or unread tape")
  IO.println "PASS the measured survivor paired positive two-vertex input returns the original arc and exact unread tape"

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  verifyVertex tape
  verifyEdge tape
  let invalidVertex := AddressedSurvivorPairedWires.vertex 0 [] tape
  let invalidEdge := AddressedSurvivorPairedWires.edge 0 [] tape
  unless invalidVertex.1.isNone && invalidEdge.1.isNone &&
    invalidVertex.2 == (ChargedSourceAssembly.vertex []).2 &&
    invalidEdge.2 == (ChargedSourceAssembly.edge []).2 do
    throw (IO.userError "malformed input lost its parser-only recorded work")
  IO.println "PASS both survivor paired solvers retain parser-only work on malformed input"
