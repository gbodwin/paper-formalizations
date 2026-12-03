import DirectedFlowCutGap.PaidIndexedPackedRom

open DirectedFlowCutGap BinaryArithmetic BinaryRational DispatchCore

def main : IO Unit := do
  let graph : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]], [(0,1)], #v[one,one,one,one]⟩
  let prices := PhysicalBinaryEdgeWire.decodeWithControl graph
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl prices.1.1
  let input := PhysicalSourceDispatch.input line.1.1
  let threshold := CheckedOriginalWires.threshold
  let old := FullPackedRom.run threshold 60000 input
  let checked := PaidIndexedPackedRom.run threshold 60000 input
  let some before := old.1 | throw (IO.userError "the packed reference did not load")
  let some after := checked.1 | throw (IO.userError "the indexed packed stream did not load")
  unless before.ticks == 60000 && after.ticks == before.ticks &&
      decide (after.reason = .fuel) && decide (after.reason = before.reason) &&
      after.state.source == before.state.source && after.state.pc == before.state.pc &&
      after.state.heap.size == before.state.heap.size && checked.2 == old.2 &&
      checked.2 == 1490304232015 do
    throw (IO.userError "the indexed dispatcher changed the positive-price prefix observations")
  IO.println s!"PASS indexed packed positive-price prefix preserves {after.ticks} ticks, {after.state.heap.size} heap cells, and fee {checked.2}"

  let tape : Bits := [true,false,true,false]
  let zeroGraph : EncodedEdgeInput.Input 2 :=
    ⟨graph.adjacency, graph.demands, #v[zero,zero,zero,zero]⟩
  let source := EncodedEdgeInput.encode zeroGraph
  let raw := PaidIndexedPackedRom.edge 0 source tape
  let oldFrame := PackedCanonicalOriginalOutput.edge 0 source tape
  let some ⟨2,.cut cut,rest⟩ := raw.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "the indexed solver did not emit the zero-price demand cut")
  unless raw == oldFrame && cut.toList.map Vector.toList == [[false,true],[false,false]] && rest == tape do
    throw (IO.userError "the indexed solver changed the completed output frame or tape")
  IO.println s!"PASS indexed packed original edge frame matches the reference cut and suffix 1010, fee {raw.2}"

  let empty : BinaryFractionalGuesses.Input 0 := ⟨#v[], [], #v[]⟩
  let vertexSource := PhysicalSourceDispatch.input empty
  let vertexFrame := PaidIndexedPackedRom.vertex 0 vertexSource tape
  let beforeVertex := PackedCanonicalOriginalOutput.vertex 0 vertexSource tape
  let some ⟨0, .cut mask, remainder⟩ := vertexFrame.1.bind MeasuredPairedOutputCodec.readVertex |
    throw (IO.userError "the indexed vertex solver did not emit the empty cut")
  unless vertexFrame == beforeVertex && mask.toList.isEmpty && remainder == tape do
    throw (IO.userError "the indexed vertex solver changed its output frame")
  IO.println s!"PASS indexed packed original vertex frame matches the reference cut and suffix 1010, fee {vertexFrame.2}"
