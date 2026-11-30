import DirectedFlowCutGap.AddressedBinaryPlanWires

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def verifyVertex (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let plan := AddressedBinaryPlan.run D
  let some (.covers rows) := plan.1 | throw (IO.userError "the measured binary vertex plan was not positive")
  unless !rows.isEmpty && plan.2 > 0 do throw (IO.userError "the vertex plan or its charge was empty")
  let free := {D with costs:=#v[one,zero,one]}
  let found := AddressedBinaryPlanWires.vertex 0 .mass (PhysicalSourceDispatch.input free) tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the nonempty vertex wire returned no cut")
  unless n==3 && (mask.toList.getD 1 false) && suffix==tape && found.2>0 do
    throw (IO.userError "the vertex wire changed the necessary internal cut or unread tape")
  IO.println "PASS a positive plan decodes and the zero-price three-vertex wire returns its internal cut and exact tape"

private def verifyEdge (tape : Bits) : IO Unit := do
  let D : EncodedEdgeInput.Input 2 := ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[zero,zero,zero,zero]⟩
  let found := AddressedBinaryPlanWires.edge 0 .mass (EncodedEdgeInput.encode D) tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the nonempty edge wire returned no cut")
  unless n==2 && mask.toList.map Vector.toList==[[false,true],[false,false]] && suffix==tape && found.2>0 do
    throw (IO.userError "the edge wire changed the cut of the original arc or unread tape")
  IO.println "PASS the zero-price two-vertex edge wire returns its original arc and exact unread tape"

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  verifyVertex tape
  verifyEdge tape
