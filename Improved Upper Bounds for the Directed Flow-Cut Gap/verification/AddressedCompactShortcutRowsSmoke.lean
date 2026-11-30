import DirectedFlowCutGap.AddressedCompactRowWires

open DirectedFlowCutGap BinaryArithmetic BinaryRational

private def verifyEdge (tape : Bits) : IO Unit := do
  let input : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[one,one,one,one]⟩
  let source := EncodedEdgeInput.encode input
  let invalid := AddressedCompactRowWires.edge 0 [] tape
  unless invalid.1.isNone && invalid.2 == (AddressedCompactSourceInput.edge []).2 do
    throw (IO.userError "the compact edge parser rejection changed")
  IO.eprintln "PASS compact original edge parser retains failure and its exact charge"
  IO.eprintln s!"Compact parser and shortcut-row edge continuation start, {source.length} literal input bits"
  let found := AddressedCompactRowWires.edge 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 |
    throw (IO.userError "the compact-parser edge entry returned no cut")
  unless n == 2 && mask.toList.map Vector.toList == [[false,true],[false,false]] &&
      suffix == tape && found.2 > 0 do
    throw (IO.userError "the compact parser changed the original arc or unread tape")
  IO.eprintln s!"PASS the compact parser and shortcut rows return the original arc and exact tape with {found.2} recorded work"

private def verifyVertex (tape : Bits) : IO Unit := do
  let input : BinaryFractionalGuesses.Input 3 :=
    ⟨#v[#v[false,true,false],#v[false,false,true],#v[false,false,false]],[(0,2)],#v[one,one,one]⟩
  let source := PhysicalSourceDispatch.input input
  let invalid := AddressedCompactRowWires.vertex 0 [] tape
  unless invalid.1.isNone && invalid.2 == (AddressedCompactSourceInput.vertex []).2 do
    throw (IO.userError "the compact vertex parser rejection changed")
  IO.eprintln "PASS compact original vertex parser retains failure and its exact charge"
  IO.eprintln s!"Compact parser and shortcut-row vertex continuation start, {source.length} literal input bits"
  let found := AddressedCompactRowWires.vertex 0 source tape
  let some ⟨n,.cut mask,suffix⟩ := found.1 |
    throw (IO.userError "the compact-parser vertex entry returned no cut")
  unless n == 3 && mask.toList.getD 1 false && suffix == tape && found.2 > 0 do
    throw (IO.userError "the compact parser changed the internal vertex cut or unread tape")
  IO.eprintln s!"PASS the compact parser and shortcut rows select the internal vertex and exact tape with {found.2} recorded work"

def main : IO Unit := do
  let tape : Bits := [true,false,true,false]
  verifyEdge tape
  verifyVertex tape
