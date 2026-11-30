import DirectedFlowCutGap.AddressedFinalFramedPairedWires

open DirectedFlowCutGap BinaryArithmetic
open AddressedFinalFramedPairedWires (vertex edge)

def main : IO Unit := do
  let tape : Bits := [true,false,true]
  let v : BinaryFractionalGuesses.Input 0 := ⟨#v[],[],#v[]⟩
  let e : EncodedEdgeInput.Input 0 := ⟨#v[],[],#v[]⟩
  let foundVertex := vertex 0 (PhysicalSourceDispatch.input v) tape
  let some ⟨nv, .cut vertexMask, vertexSuffix⟩ := foundVertex.1 |
    throw (IO.userError "the framed paired vertex entry returned no cut")
  unless nv == 0 && vertexMask.toList.isEmpty && vertexSuffix == tape && foundVertex.2 > 0 do
    throw (IO.userError "the framed paired vertex entry changed the cut or unread tape")
  IO.println "PASS the compact-framed paired vertex entry returns the empty cut and exact unread tape"
  let foundEdge := edge 0 (EncodedEdgeInput.encode e) tape
  let some ⟨ne, .cut edgeMask, edgeSuffix⟩ := foundEdge.1 |
    throw (IO.userError "the framed paired edge entry returned no cut")
  unless ne == 0 && edgeMask.toList.isEmpty && edgeSuffix == tape && foundEdge.2 > 0 do
    throw (IO.userError "the framed paired edge entry changed the cut or unread tape")
  IO.println "PASS the compact-framed paired edge entry returns the empty cut and exact unread tape"
  let malformed : Bits := [true]
  let rejectedVertex := vertex 0 malformed tape
  let rejectedEdge := edge 0 malformed tape
  unless rejectedVertex.1.isNone && rejectedEdge.1.isNone &&
      rejectedVertex.2 == (AddressedCompactSourceInput.vertex malformed).2 &&
      rejectedEdge.2 == (AddressedCompactSourceInput.edge malformed).2 do
    throw (IO.userError "the failed framed entries spent work after parser rejection")
  IO.println "PASS both truncated original formats retain exactly their compact parser charges"
