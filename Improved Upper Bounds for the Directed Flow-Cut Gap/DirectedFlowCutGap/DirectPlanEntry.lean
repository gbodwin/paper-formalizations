import DirectedFlowCutGap.DirectPlanEdge

/-! Reference observations on arbitrary input words. Both modes use one
plan within a probe. Partial application alone does not guarantee that the
compiled code reuses that plan when called on different tapes.
The equalities concern every bit of the result including the unused tape.
They do not transport execution costs. -/
namespace DirectedFlowCutGap.DirectPlanEntry
open BinaryArithmetic (Bits value)
open PhysicalCoverAccess (Read)

def vertex (s k : Bits) : Bits → Option Bits :=
  match (ChargedSourceAssembly.vertex s).1 with
  | none => fun _ => none
  | some ⟨_,D⟩ => DirectPlanVertex.frame (value k) D (DirectPlanVertex.prepare D)

def edge (s k : Bits) : Bits → Option Bits :=
  match (ChargedSourceAssembly.edge s).1 with
  | none => fun _ => none
  | some ⟨_,D⟩ =>
    let data := EncodedEdgeInput.decodeInput D
    DirectPlanEdge.frame (value k) data (DirectPlanEdge.prepare data)

theorem vertex_eq (s k tape : Bits) :
    vertex s k tape = (CompactBinarySolver.vertex s k tape).1 := by
  unfold vertex
  rw [ChargedSourceAssembly.vertex_value]
  cases parsed : EncodedVertexInput.parse s with
  | none =>
    rw [(CompactBinarySolver.outputs s k tape).1,(CompactCanonicalOutput.exact_bytes _ s tape).1]
    simp only [AddressedPairedVertex.run,Read.bind_value,AddressedCompactSourceInput.vertex_value,
      parsed,Option.bind_none,Option.map_none]
  | some a =>
    obtain ⟨n,D⟩ := a
    exact DirectPlanVertex.exact_bytes s k D parsed tape

theorem edge_eq (s k tape : Bits) :
    edge s k tape = (CompactBinarySolver.edge s k tape).1 := by
  unfold edge
  rw [ChargedSourceAssembly.edge_value]
  cases parsed : EncodedEdgeInput.parse s with
  | none =>
    rw [(CompactBinarySolver.outputs s k tape).2,(CompactCanonicalOutput.exact_bytes _ s tape).2]
    simp only [AddressedPairedEdge.run,Read.bind_value,AddressedCompactSourceInput.edge_value,
      parsed,Option.bind_none,Option.map_none]
  | some a =>
    obtain ⟨n,D⟩ := a
    exact DirectPlanEdge.exact_bytes s k D parsed tape

end DirectedFlowCutGap.DirectPlanEntry
