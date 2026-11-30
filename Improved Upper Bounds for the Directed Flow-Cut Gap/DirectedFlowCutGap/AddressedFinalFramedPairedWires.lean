import DirectedFlowCutGap.AddressedFinalProjectionWires
import DirectedFlowCutGap.AddressedCompactFramedWires

/-! Join the compact literal parser to the binary fractional plan and the
paired solvers with addressed final mask projections. -/
namespace DirectedFlowCutGap.AddressedFinalFramedPairedWires

open BinaryArithmetic (Bits)
open AddressedFractionalEntry (VertexData EdgeData vertexSpec edgeSpec)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedCompactSourceInput (validationPolynomial validationPolynomial_eval)
open PhysicalCoverAccess (Read)
open Polynomial

def vertexEntry : Bits → Read (Σ n, VertexData n) :=
  AddressedFractionalEntry.vertexWithReader AddressedCompactSourceInput.vertex AddressedBinaryPlan.run

def edgeEntry : Bits → Read (Σ n, EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader AddressedCompactSourceInput.edge AddressedBinaryPlan.run

theorem vertexEntry_value (source : Bits) :
    (vertexEntry source).1 = (EncodedVertexInput.parse source).map vertexSpec :=
  AddressedFractionalEntry.vertexWithReader_value _ AddressedCompactSourceInput.vertex_value _
    AddressedBinaryPlan.run_value source

theorem edgeEntry_value (source : Bits) :
    (edgeEntry source).1 = (EncodedEdgeInput.parse source).map edgeSpec :=
  AddressedFractionalEntry.edgeWithReader_value _ AddressedCompactSourceInput.edge_value _
    AddressedBinaryPlan.run_value source

theorem vertexEntry_polynomial :
    ∃ p : Polynomial ℕ, ∀ source, (vertexEntry source).2 ≤ p.eval source.length :=
  AddressedFractionalEntry.vertexWithReader_polynomial _ AddressedCompactSourceInput.vertex_value validationPolynomial
    (fun source => (AddressedCompactSourceInput.vertex_paid source).trans_eq (validationPolynomial_eval source.length).symm)
    _ AddressedBinaryPlan.run_polynomial

theorem edgeEntry_polynomial :
    ∃ p : Polynomial ℕ, ∀ source, (edgeEntry source).2 ≤ p.eval source.length :=
  AddressedFractionalEntry.edgeWithReader_polynomial _ AddressedCompactSourceInput.edge_value validationPolynomial
    (fun source => (AddressedCompactSourceInput.edge_paid source).trans_eq (validationPolynomial_eval source.length).symm)
    _ AddressedBinaryPlan.run_polynomial

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsingRounding AddressedFinalProjectionWires.run vertexEntry κ source tape

def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsingRounding AddressedFinalProjectionWires.run edgeEntry κ source tape

private theorem bind_replace {A B : Type} (next previous : Read A) (finish : A → Read B)
    (equal : next.1 = previous.1) :
    (Read.bind next finish).1 = (Read.bind previous finish).1 ∧
      (Read.bind next finish).2 + previous.2 = (Read.bind previous finish).2 + next.2 := by
  unfold Read.bind
  rw [equal]
  cases previous.1 <;> simp [Nat.add_comm, Nat.add_left_comm]

theorem vertex_charge (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1 = (AddressedFinalProjectionWires.vertex κ source tape).1 ∧
      (vertex κ source tape).2 + (AddressedBinaryPlanWires.vertexEntry source).2 =
        (AddressedFinalProjectionWires.vertex κ source tape).2 + (vertexEntry source).2 :=
  bind_replace _ _ _ ((vertexEntry_value source).trans (AddressedBinaryPlanWires.vertexEntry_value source).symm)

theorem edge_charge (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1 = (AddressedFinalProjectionWires.edge κ source tape).1 ∧
      (edge κ source tape).2 + (AddressedBinaryPlanWires.edgeEntry source).2 =
        (AddressedFinalProjectionWires.edge κ source tape).2 + (edgeEntry source).2 :=
  bind_replace _ _ _ ((edgeEntry_value source).trans (AddressedBinaryPlanWires.edgeEntry_value source).symm)

theorem vertex_polynomial :
    ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length + κ) := by
  obtain ⟨prior, priorPaid⟩ := AddressedFinalProjectionWires.vertex_polynomial
  obtain ⟨prep, prepPaid⟩ := vertexEntry_polynomial
  refine ⟨prior + prep, fun κ source tape => ?_⟩
  rw [eval_add]
  have replace := (vertex_charge κ source tape).2
  have entry := (prepPaid source).trans
    (PhysicalIntegerRoundingCost.eval_mono prep (Nat.le_add_right _ κ))
  have previous := priorPaid κ source tape
  omega

theorem edge_polynomial :
    ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length + κ) := by
  obtain ⟨prior, priorPaid⟩ := AddressedFinalProjectionWires.edge_polynomial
  obtain ⟨prep, prepPaid⟩ := edgeEntry_polynomial
  refine ⟨prior + prep, fun κ source tape => ?_⟩
  rw [eval_add]
  have replace := (edge_charge κ source tape).2
  have entry := (prepPaid source).trans
    (PhysicalIntegerRoundingCost.eval_mono prep (Nat.le_add_right _ κ))
  have previous := priorPaid κ source tape
  omega

end DirectedFlowCutGap.AddressedFinalFramedPairedWires
