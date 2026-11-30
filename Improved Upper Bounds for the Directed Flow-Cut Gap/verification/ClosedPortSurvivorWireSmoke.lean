import DirectedFlowCutGap.AddressedClosedPortLayoutWires

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def vertexPath (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let found := AddressedClosedPortLayoutWires.vertexWithSurvivorPreparation 0 .mass (PhysicalSourceDispatch.input D) tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the vertex wire returned no cut")
  unless n == 3 && mask.toList.getD 1 false && suffix == tape && 0 < found.2 do
    throw (IO.userError "the measured survivor preparation changed the positive vertex path result")
  IO.println "PASS measured survivor preparation isolate the internal vertex of the original path and preserve its tape"

private def originalArc (tape : Bits) : IO Unit := do
  let D : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let found := AddressedClosedPortLayoutWires.edgeWithSurvivorPreparation 0 .size (EncodedEdgeInput.encode D) tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 | throw (IO.userError "the edge wire returned no cut")
  unless n == 2 && mask.toList.map Vector.toList == [[false,true],[false,false]] &&
      suffix == tape && 0 < found.2 do
    throw (IO.userError "the measured survivor preparation changed the original edge result")
  IO.println "PASS measured survivor preparation return the original arc and preserve tape in the edge size mode"

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  vertexPath tape
  originalArc tape
  let invalidVertex := AddressedClosedPortLayoutWires.vertexWithSurvivorPreparation 0 .mass [] tape
  let invalidEdge := AddressedClosedPortLayoutWires.edgeWithSurvivorPreparation 0 .size [] tape
  unless invalidVertex.1.isNone && invalidEdge.1.isNone &&
      invalidVertex.2 == (ChargedSourceAssembly.vertex []).2 &&
      invalidEdge.2 == (ChargedSourceAssembly.edge []).2 do
    throw (IO.userError "a malformed source lost its parser-only charge")
  IO.println "PASS the measured survivor-preparation entries retain parser-only work on malformed input"
