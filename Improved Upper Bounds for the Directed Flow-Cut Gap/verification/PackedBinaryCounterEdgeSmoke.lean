import DirectedFlowCutGap.ReservedPackedEdge

open DirectedFlowCutGap BinaryArithmetic BinaryRational

def main : IO Unit := do
  let graph : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[zero,zero,zero,zero]⟩
  let source := EncodedEdgeInput.encode graph
  let tape : Bits := [true,false,true,false]
  let refreshed := ReservedPackedEdge.edgeWithBinaryCounters 0 source tape
  let old := ReservedPackedEdge.edgeWithFuelReservation 0 source tape
  let some ⟨2,.cut mask,rest⟩ := refreshed.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "the reserved edge entry did not emit a cut")
  unless refreshed.1 == old.1 && rest == tape && mask.toList.map Vector.toList == [[false,true],[false,false]] do
    throw (IO.userError "the new and old original packed output frames disagree")
  unless old.2 ≤ refreshed.2 do
    throw (IO.userError "the new counter ledger dropped prior reserved work")
  IO.println s!"PASS zero-price binary-counter packed frame and exact unread tape, added counter work {refreshed.2-old.2}"
