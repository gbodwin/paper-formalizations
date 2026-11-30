import DirectedFlowCutGap.AddressedClosedPortWires

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def verifyVertex (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let found := AddressedClosedPortWires.vertex 0 .mass (PhysicalSourceDispatch.input D) tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the nonempty vertex wire returned no cut")
  unless n==3 && (mask.toList.getD 1 false) && suffix==tape && found.2>0 do
    throw (IO.userError "the vertex wire changed the necessary internal cut or unread tape")
  IO.println "PASS closed-port mass rounding returns the internal vertex and exact unread tape from the original positive-price path"

private def verifyEdge (tape : Bits) : IO Unit := do
  let D : EncodedEdgeInput.Input 2 := ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let found := AddressedClosedPortWires.edge 0 .size (EncodedEdgeInput.encode D) tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the nonempty edge wire returned no cut")
  unless n==2 && mask.toList.map Vector.toList==[[false,true],[false,false]] && suffix==tape && found.2>0 do
    throw (IO.userError "the edge wire changed the cut of the original arc or unread tape")
  IO.println "PASS closed-port size rounding returns the original arc and exact unread tape from the positive-price edge input"

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  verifyVertex tape
  verifyEdge tape
  let invalidVertex := AddressedClosedPortWires.vertex 0 .mass [] tape
  let invalidEdge := AddressedClosedPortWires.edge 0 .size [] tape
  unless invalidVertex.1.isNone && invalidEdge.1.isNone &&
    invalidVertex.2 == (ChargedSourceAssembly.vertex []).2 &&
    invalidEdge.2 == (ChargedSourceAssembly.edge []).2 do
    throw (IO.userError "a malformed input lost its parser-only charge")
  IO.println "PASS both original closed-port entries retain parser-only work on malformed input"
