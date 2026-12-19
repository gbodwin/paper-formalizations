import DirectedFlowCutGap.CompactPrefixLaw

/-! The actual binary solvers are probes for their finite trees. Their
first complete frames use the reference encoding with no trailing bits. -/
namespace DirectedFlowCutGap.CompactPrefixFrames
open BinaryArithmetic (Bits value)
open CompactPrefixLaw (Agrees law)
open CompactPrefixLoop (vertex edge)
open CompactFreshBits (Report)
open CompactFairWord (coin)
open CompactBinarySolver (length)
open FiniteDrawTrees (ideal within_mono)

def encodeV {n : ℕ} (a : EncodedVertexSolver.Output n) (t : Bits) :=
  (MeasuredPairedOutputCodec.vertex ⟨n,a,t⟩).1

def encodeE {n : ℕ} (a : EncodedEdgeSolver.Output n) (t : Bits) :=
  (MeasuredPairedOutputCodec.edge ⟨n,a,t⟩).1

theorem vertex_probe {n : ℕ} (s k : Bits) (D : BinaryFractionalGuesses.Input n)
    (parsed : EncodedVertexInput.parse s = some ⟨n,D⟩) :
    Agrees (CompactBinarySolver.vertex s k) encodeV [] (PhysicalPairedVertex.tree (value k) D) := by
  intro t
  rw [List.nil_append,(CompactBinarySolver.outputs s k t).1,
    (CompactCanonicalOutput.exact_bytes (value k) s t).1,
    AddressedPairedVertex.run_observe (value k) D s t parsed,Option.map_map]
  rfl

theorem edge_probe {n : ℕ} (s k : Bits) (D : EncodedEdgeInput.Input n)
    (parsed : EncodedEdgeInput.parse s = some ⟨n,D⟩) :
    Agrees (CompactBinarySolver.edge s k) encodeE []
      (PhysicalPairedEdge.tree (value k) (EncodedEdgeInput.decodeInput D)) := by
  intro t
  rw [List.nil_append,(CompactBinarySolver.outputs s k t).2,
    (CompactCanonicalOutput.exact_bytes (value k) s t).2,
    AddressedPairedEdge.run_observe (value k) D s t parsed,Option.map_map]
  rfl

theorem vertex_law {n : ℕ} (s k : Bits) (D : BinaryFractionalGuesses.Input n)
    (parsed : EncodedVertexInput.parse s = some ⟨n,D⟩) :
    (vertex coin s k).map Report.frame = (ideal (PhysicalPairedVertex.tree (value k) D)).map
      (fun a => some (encodeV a [])) := by
  have enough : PhysicalPairedVertex.tapeBudget (value k) D ≤ length s k := by
    rw [CompactBinarySolver.length_eq]
    exact CompactTapeBudget.vertex _ D s parsed
  exact law _ _ _ (PhysicalPairedVertex.tree_binary (value k) D)
    (CompactTapeRequest.request s k).1 [] ((CompactTapeRequest.request s k).2+4)
    (within_mono (PhysicalPairedVertex.tree_within _ D) enough) (vertex_probe _ _ _ parsed)

theorem edge_law {n : ℕ} (s k : Bits) (D : EncodedEdgeInput.Input n)
    (parsed : EncodedEdgeInput.parse s = some ⟨n,D⟩) :
    (edge coin s k).map Report.frame =
      (ideal (PhysicalPairedEdge.tree (value k) (EncodedEdgeInput.decodeInput D))).map
        (fun a => some (encodeE a [])) := by
  let G := EncodedEdgeInput.decodeInput D
  have enough : PhysicalPairedEdge.tapeBudget (value k) G ≤ length s k := by
    rw [CompactBinarySolver.length_eq]
    exact CompactTapeBudget.edge _ D s parsed
  exact law _ _ _ (PhysicalPairedEdge.tree_binary (value k) G)
    (CompactTapeRequest.request s k).1 [] ((CompactTapeRequest.request s k).2+4)
    (within_mono (PhysicalPairedEdge.tree_within _ G) enough) (edge_probe _ _ _ parsed)

end DirectedFlowCutGap.CompactPrefixFrames
