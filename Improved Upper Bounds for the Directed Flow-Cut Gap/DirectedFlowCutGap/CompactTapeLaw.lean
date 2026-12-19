import DirectedFlowCutGap.CompactTapeBudget

/-! The cut distribution is unchanged on any longer uniform tape.
In particular one need not compute any input-specific price widths
before drawing a tape of the length specified by the common allowance. -/
namespace DirectedFlowCutGap.CompactTapeLaw
open BinaryArithmetic (Bits)
open CompactPriceLaw (vertexTrial edgeTrial)
open EncodedSolverBits (fairTape run_fairTape)
open FiniteDrawTrees (within_mono)
open MeasuredPairedCutSearch (unpack_map)

theorem vertex {n k : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (s : Bits)
    (parsed : EncodedVertexInput.parse s = some ⟨n,D⟩)
    (enough : PhysicalPairedVertex.tapeBudget κ D ≤ k) :
    (fairTape k).map (vertexTrial n κ s) =
      (fairTape (PhysicalPairedVertex.tapeBudget κ D)).map (vertexTrial n κ s) := by
  rw [CompactPriceLaw.vertex_eq,AddressedPairedVertex.fairTape κ D s parsed,
    ← run_fairTape (within_mono (PhysicalPairedVertex.tree_within κ D) enough)
      (PhysicalPairedVertex.tree_binary κ D)]
  apply congrArg ((fairTape k).map)
  funext bits
  rw [AddressedPairedVertex.tapeOutput,AddressedPairedVertex.run_observe κ D s bits parsed,
    unpack_map,PairedCutSearch.observeTape,Option.map_map]
  rfl

theorem edge {n k : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (s : Bits)
    (parsed : EncodedEdgeInput.parse s = some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ k) :
    (fairTape k).map (edgeTrial n κ s) =
      (fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
        (edgeTrial n κ s) := by
  let G := EncodedEdgeInput.decodeInput D
  rw [CompactPriceLaw.edge_eq,AddressedPairedEdge.fairTape κ D s parsed,
    ← run_fairTape (within_mono (PhysicalPairedEdge.tree_within κ G) enough)
      (PhysicalPairedEdge.tree_binary κ G)]
  apply congrArg ((fairTape k).map)
  funext bits
  rw [AddressedPairedEdge.tapeOutput,AddressedPairedEdge.run_observe κ D s bits parsed,
    unpack_map,PairedCutSearch.observeTape,Option.map_map]
  rfl

end DirectedFlowCutGap.CompactTapeLaw
