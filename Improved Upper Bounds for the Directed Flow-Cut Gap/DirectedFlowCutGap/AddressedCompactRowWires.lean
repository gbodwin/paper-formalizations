import DirectedFlowCutGap.AddressedRowClosurePairedWires
import DirectedFlowCutGap.AddressedFinalFramedPairedWires

/-! Use the compact parser with the ordinary shortcut-row continuation. -/
namespace DirectedFlowCutGap.AddressedCompactRowWires

open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedFinalFramedPairedWires (vertexEntry edgeEntry vertexEntry_value edgeEntry_value
  vertexEntry_polynomial edgeEntry_polynomial)
open AddressedRowClosurePairedWires (run)
open Polynomial

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsingRounding run vertexEntry κ source tape

def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsingRounding run edgeEntry κ source tape

private theorem same_entry {A B : Type} (actual prior : Read A) (finish : A → Read B)
    (same : actual.1 = prior.1) :
    (Read.bind actual finish).1 = (Read.bind prior finish).1 ∧
      (Read.bind actual finish).2+prior.2 = (Read.bind prior finish).2+actual.2 := by
  unfold Read.bind
  rw [same]
  cases prior.1 <;> simp [Nat.add_comm, Nat.add_left_comm]

theorem vertex_refines (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1 = (AddressedRowClosurePairedWires.vertex κ source tape).1 ∧
      (vertex κ source tape).2+(AddressedBinaryPlanWires.vertexEntry source).2 =
        (AddressedRowClosurePairedWires.vertex κ source tape).2+(vertexEntry source).2 :=
  same_entry _ _ _ ((vertexEntry_value source).trans (AddressedBinaryPlanWires.vertexEntry_value source).symm)

theorem edge_refines (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1 = (AddressedRowClosurePairedWires.edge κ source tape).1 ∧
      (edge κ source tape).2+(AddressedBinaryPlanWires.edgeEntry source).2 =
        (AddressedRowClosurePairedWires.edge κ source tape).2+(edgeEntry source).2 :=
  same_entry _ _ _ ((edgeEntry_value source).trans (AddressedBinaryPlanWires.edgeEntry_value source).symm)

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertex κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,prior⟩ := AddressedRowClosurePairedWires.vertex_polynomial
  obtain ⟨q,prepare⟩ := vertexEntry_polynomial
  refine ⟨p+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have sourcePaid := (prepare source).trans (PhysicalIntegerRoundingCost.eval_mono q (Nat.le_add_right _ κ))
  have old := prior κ source tape
  have replaced := (vertex_refines κ source tape).2
  omega

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edge κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,prior⟩ := AddressedRowClosurePairedWires.edge_polynomial
  obtain ⟨q,prepare⟩ := edgeEntry_polynomial
  refine ⟨p+q, fun κ source tape => ?_⟩
  simp only [eval_add]
  have sourcePaid := (prepare source).trans (PhysicalIntegerRoundingCost.eval_mono q (Nat.le_add_right _ κ))
  have old := prior κ source tape
  have replaced := (edge_refines κ source tape).2
  omega

end DirectedFlowCutGap.AddressedCompactRowWires
