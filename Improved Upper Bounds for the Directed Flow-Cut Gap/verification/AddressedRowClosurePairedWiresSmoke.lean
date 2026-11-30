import DirectedFlowCutGap.AddressedRowClosurePairedWires

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def verifyVertex (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let plan := AddressedBinaryPlan.run D
  let some (.covers rows) := plan.1 | throw (IO.userError "the measured binary vertex plan was not positive")
  unless !rows.isEmpty && plan.2 > 0 do throw (IO.userError "the vertex plan or its charge was empty")
  let source := PhysicalSourceDispatch.input D
  let found := AddressedRowClosurePairedWires.vertex 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the nonempty vertex wire returned no cut")
  unless n==3 && (mask.toList.getD 1 false) && suffix==tape && found.2>0 do
    throw (IO.userError "the vertex wire changed the necessary internal cut or unread tape")
  IO.eprintln "PASS the paired vertex wire with addressed original port and pivot fields returns the internal cut and exact unread tape with recorded work"

private def verifyEdge (tape : Bits) : IO Unit := do
  let D : EncodedEdgeInput.Input 2 := ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let source := EncodedEdgeInput.encode D
  let found := AddressedRowClosurePairedWires.edge 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the nonempty edge wire returned no cut")
  unless n==2 && mask.toList.map Vector.toList==[[false,true],[false,false]] && suffix==tape && found.2>0 do
    throw (IO.userError "the edge wire changed the cut of the original arc or unread tape")
  IO.eprintln "PASS the paired edge wire with addressed original port and pivot fields returns the original arc and exact unread tape with recorded work"

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  IO.eprintln "Addressed row edge entry start"
  verifyEdge tape
  IO.eprintln "Addressed row vertex entry start"
  verifyVertex tape
  let invalidVertex := AddressedRowClosurePairedWires.vertex 0 [] tape
  let invalidEdge := AddressedRowClosurePairedWires.edge 0 [] tape
  unless invalidVertex.1.isNone && invalidEdge.1.isNone &&
    invalidVertex.2 == (ChargedSourceAssembly.vertex []).2 &&
    invalidEdge.2 == (ChargedSourceAssembly.edge []).2 do
    throw (IO.userError "malformed input lost its parser-only recorded work")
  IO.eprintln "PASS both paired solvers with addressed original port and pivot fields retain parser-only work on malformed input"
