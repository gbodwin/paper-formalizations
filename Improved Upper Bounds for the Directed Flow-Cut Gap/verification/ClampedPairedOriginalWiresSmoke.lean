import DirectedFlowCutGap.AddressedSampleFramePairedWires

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def vertex (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let source := PhysicalSourceDispatch.input D
  let observed := AddressedSampleFramePairedWires.vertexWithClampedMachineSetup 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := observed.1 | throw (IO.userError "clamped original vertex wire returned no cut")
  unless n == 3 && mask.toList == [false,true,false] && suffix == tape && observed.2 > 0 do
    throw (IO.userError "clamped vertex wire changed the cut, tape or accounting")
  IO.println "PASS the clamped original vertex wire returns the internal vertex and the exact tape"

private def infeasibleVertex (tape : Bits) : IO Unit := do
  let D : BinaryFractionalGuesses.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one]⟩
  let source := PhysicalSourceDispatch.input D
  let observed := AddressedSampleFramePairedWires.vertexWithClampedMachineSetup 0 source tape
  let some ⟨n,.infeasible (s,t),suffix⟩ := observed.1 |
    throw (IO.userError "clamped original vertex wire lost the infeasibility witness")
  unless n == 2 && (s.val,t.val) == (0,1) && suffix == tape do
    throw (IO.userError "clamped vertex wire changed the infeasibility witness or tape")
  IO.println "PASS the clamped original vertex wire preserves the infeasible demand and the exact tape"

private def edge (tape : Bits) : IO Unit := do
  let D : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let source := EncodedEdgeInput.encode D
  let observed := AddressedSampleFramePairedWires.edgeWithClampedMachineSetup 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := observed.1 | throw (IO.userError "clamped original edge wire returned no cut")
  unless n == 2 && mask.toList.map Vector.toList == [[false,true],[false,false]] &&
      suffix == tape && observed.2 > 0 do
    throw (IO.userError "clamped edge wire changed the cut, tape or accounting")
  IO.println "PASS the clamped original edge wire returns the original arc and the exact tape"

def main : IO Unit := do
  let tape := [true,false,true,false]
  let v := AddressedSampleFramePairedWires.vertexWithClampedMachineSetup 0 [] tape
  let e := AddressedSampleFramePairedWires.edgeWithClampedMachineSetup 0 [] tape
  unless v.1.isNone && e.1.isNone && v.2 == (ChargedSourceAssembly.vertex []).2 &&
      e.2 == (ChargedSourceAssembly.edge []).2 do
    throw (IO.userError "clamped original wires must retain parser work on malformed input")
  IO.println "PASS the clamped original wires preserve the parser-only charge on malformed input"
  vertex tape
  infeasibleVertex tape
  edge tape
