import DirectedFlowCutGap.AddressedRowClosurePairedWires

/-! Execute both original paired inputs with addressed rows in each cover
sample. -/
namespace DirectedFlowCutGap.AddressedRowFramePairedWires

open BinaryArithmetic (Bits)
open Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedBinaryPlanWires (vertexEntry vertexEntry_value edgeEntry edgeEntry_value)
open AddressedRowClosurePairedWires (run run_accounted run_polynomial)

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsingAddressedFrames run vertexEntry κ source tape

theorem vertex_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertex κ source tape).1 = (AddressedRowClosurePairedWires.vertex κ source tape).1 ∧
    (vertex κ source tape).2 ≤ (AddressedRowClosurePairedWires.vertex κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) :=
  AddressedSharedPairedWires.vertexUsingAddressedFrames_refines run run_accounted run_polynomial
    vertexEntry vertexEntry_value

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1 = (AddressedRowClosurePairedWires.vertex κ source tape).1 := by
  obtain ⟨_, same⟩ := vertex_refines
  exact (same κ source tape).1

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertex κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨r, prior⟩ := AddressedRowClosurePairedWires.vertex_polynomial
  obtain ⟨p, compared⟩ := vertex_refines
  refine ⟨r+p+p, fun κ source tape => ?_⟩
  simp only [eval_add]
  have old := prior κ source tape
  have new := (compared κ source tape).2
  omega

def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsingAddressedFrames run edgeEntry κ source tape

theorem edge_refines : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edge κ source tape).1 = (AddressedRowClosurePairedWires.edge κ source tape).1 ∧
    (edge κ source tape).2 ≤ (AddressedRowClosurePairedWires.edge κ source tape).2+
      p.eval (source.length+κ)+p.eval (source.length+κ) :=
  AddressedSharedPairedWires.edgeUsingAddressedFrames_refines run run_accounted run_polynomial
    edgeEntry edgeEntry_value

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1 = (AddressedRowClosurePairedWires.edge κ source tape).1 := by
  obtain ⟨_, same⟩ := edge_refines
  exact (same κ source tape).1

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edge κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨r, prior⟩ := AddressedRowClosurePairedWires.edge_polynomial
  obtain ⟨p, compared⟩ := edge_refines
  refine ⟨r+p+p, fun κ source tape => ?_⟩
  simp only [eval_add]
  have old := prior κ source tape
  have new := (compared κ source tape).2
  omega

end DirectedFlowCutGap.AddressedRowFramePairedWires
