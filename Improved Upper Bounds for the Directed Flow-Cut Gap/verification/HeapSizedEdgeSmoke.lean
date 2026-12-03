import DirectedFlowCutGap.ReservedPackedEdge

open DirectedFlowCutGap BinaryArithmetic BinaryRational

def main : IO Unit := do
  let graph : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[zero,zero,zero,zero]⟩
  let source := EncodedEdgeInput.encode graph
  let tape : Bits := [true,false,true,false]
  let fresh := ReservedPackedEdge.edgeWithHeapSizedTerminal 0 source tape
  let old := ReservedPackedEdge.edgeWithProvedTermination 0 source tape
  let some ⟨2,.cut mask,rest⟩ := fresh.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "heap-sized terminal entry did not emit a cut")
  unless fresh.1 == old.1 && rest == tape && mask.toList.map Vector.toList == [[false,true],[false,false]] do
    throw (IO.userError "the terminal-only and older original packed frames disagree")
  IO.println s!"PASS heap-sized original zero-price cut frame and exact unread tape, recorded charge {fresh.2}"
  unless (ReservedPackedEdge.edgeWithHeapSizedTerminal 0 [] tape).1.isNone do
    throw (IO.userError "malformed source unexpectedly parsed")
  IO.println "PASS heap-sized original entry rejected a malformed source"
