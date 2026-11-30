import DirectedFlowCutGap.AddressedCompactOriginalWires

open DirectedFlowCutGap BinaryArithmetic

private def vertex (tape : Bits) : IO Unit := do
  let input : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let source := PhysicalSourceDispatch.input input
  let actual := AddressedCompactOriginalWires.vertex 0 .size source tape
  let some ⟨n,.cut mask,suffix⟩ := actual.1 |
    throw (IO.userError "the compact vertex entry did not return a cut")
  unless n == 0 && mask.toList.isEmpty && suffix == tape && actual.2 > 0 do
    throw (IO.userError "the compact vertex entry changed the empty cut, suffix or charge")
  IO.println "PASS the original vertex source reaches the compact fractional table and returns the empty cut and literal suffix"

private def edge (tape : Bits) : IO Unit := do
  let input : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let source := EncodedEdgeInput.encode input
  let actual := AddressedCompactOriginalWires.edge 0 .mass source tape
  let some ⟨n,.cut mask,suffix⟩ := actual.1 |
    throw (IO.userError "the compact edge entry did not return a cut")
  unless n == 0 && mask.toList.isEmpty && suffix == tape && actual.2 > 0 do
    throw (IO.userError "the compact edge entry changed the empty cut, suffix or charge")
  IO.println "PASS the original edge source reaches the compact fractional table and returns the empty cut and literal suffix"

def main : IO Unit := do
  let tape := [true,false,true]
  vertex tape
  edge tape
  let failedVertex := AddressedCompactOriginalWires.vertex 0 .size [true] tape
  let failedEdge := AddressedCompactOriginalWires.edge 0 .mass [true] tape
  unless failedVertex.1.isNone && failedEdge.1.isNone && failedVertex.2 > 0 && failedEdge.2 > 0 do
    throw (IO.userError "a compact original entry accepted a truncated source or lost its charge")
  IO.println "PASS both compact original entries reject truncated source bits with their validation charge"
