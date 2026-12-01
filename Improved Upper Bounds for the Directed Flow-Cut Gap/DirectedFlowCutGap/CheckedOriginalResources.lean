import DirectedFlowCutGap.CheckedCanonicalResources
import DirectedFlowCutGap.CheckedOriginalWires

/-! Use the recorded fractional-work model on both literal graph entries.
The emitted cuts, witnesses and unread tape remain those of the existing
checked wires. -/
namespace DirectedFlowCutGap.CheckedOriginalResources

open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open BinaryArithmetic (Bits)
open AddressedFractionalEntry (Runner VertexData EdgeData)
open AddressedFractionalWires (VertexOutput EdgeOutput)

private structure PlanRunner where
  run : Runner
  exactRun : ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    run D = CheckedCanonicalResources.measured CheckedOriginalWires.threshold D

-- Keep kernel conversion at the reader boundary. Both projections of the
-- concrete runner are certified by exactRun.
private opaque runner : PlanRunner := ⟨fun D => CheckedCanonicalResources.measured CheckedOriginalWires.threshold D,
  fun _ => rfl⟩

attribute [local irreducible] CheckedCanonicalResources.measured CheckedCanonicalPlan.compute
  BinaryFractionalGuesses.solveInput

private theorem runner_value {n : Nat} (D : BinaryFractionalGuesses.Input n) :
    (runner.run D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  rw [runner.exactRun]
  have positive : 0 < CheckedOriginalWires.threshold := by decide
  exact (CheckedCanonicalResources.measured_value CheckedOriginalWires.threshold D).trans
    (CheckedCanonicalPlan.compute_eq D positive)

private theorem runner_polynomial :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (runner.run D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨p,paid⟩ := CheckedCanonicalResources.measured_polynomial CheckedOriginalWires.threshold
  refine ⟨p,?_⟩
  intro n D
  rw [runner.exactRun]
  exact paid D

private theorem vertex_parser_work (source : Bits) :
    (AddressedCompactSourceInput.vertex source).2 ≤ AddressedCompactSourceInput.validationPolynomial.eval source.length := by
  rw [AddressedCompactSourceInput.validationPolynomial_eval]
  exact AddressedCompactSourceInput.vertex_paid source

private theorem edge_parser_work (source : Bits) :
    (AddressedCompactSourceInput.edge source).2 ≤ AddressedCompactSourceInput.validationPolynomial.eval source.length := by
  rw [AddressedCompactSourceInput.validationPolynomial_eval]
  exact AddressedCompactSourceInput.edge_paid source

def vertexEntry : Bits → Read (Σ n, VertexData n) :=
  AddressedFractionalEntry.vertexWithReader AddressedCompactSourceInput.vertex runner.run

def edgeEntry : Bits → Read (Σ n, EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader AddressedCompactSourceInput.edge runner.run

attribute [local irreducible] AddressedFractionalEntry.vertexWithReader AddressedFractionalEntry.edgeWithReader
  AddressedCompactSourceInput.vertex AddressedCompactSourceInput.edge

theorem vertex_entry_value (source : Bits) :
    (vertexEntry source).1 = (EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec := by
  unfold vertexEntry
  exact AddressedFractionalEntry.vertexWithReader_value AddressedCompactSourceInput.vertex
    AddressedCompactSourceInput.vertex_value runner.run runner_value source

theorem edge_entry_value (source : Bits) :
    (edgeEntry source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec := by
  unfold edgeEntry
  exact AddressedFractionalEntry.edgeWithReader_value AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value runner.run runner_value source

theorem vertex_entry_polynomial : ∃ p : Polynomial Nat, ∀ source : Bits,
    (vertexEntry source).2 ≤ p.eval source.length := by
  unfold vertexEntry
  exact AddressedFractionalEntry.vertexWithReader_polynomial AddressedCompactSourceInput.vertex
    AddressedCompactSourceInput.vertex_value AddressedCompactSourceInput.validationPolynomial
    vertex_parser_work runner.run runner_polynomial

theorem edge_entry_polynomial : ∃ p : Polynomial Nat, ∀ source : Bits,
    (edgeEntry source).2 ≤ p.eval source.length := by
  unfold edgeEntry
  exact AddressedFractionalEntry.edgeWithReader_polynomial AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value AddressedCompactSourceInput.validationPolynomial
    edge_parser_work runner.run runner_polynomial

def vertex (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsing vertexEntry confidence source tape

def edge (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsing edgeEntry confidence source tape

private theorem vertex_refines (confidence : Nat) (source tape : Bits) :
    (vertex confidence source tape).1 = (AddressedSharedPairedWires.vertex confidence source tape).1 ∧
      (vertex confidence source tape).2 ≤ (AddressedSharedPairedWires.vertex confidence source tape).2+(vertexEntry source).2 := by
  unfold vertex
  have accepted := (vertex_entry_value source).trans (AddressedCompactFramedWires.vertexEntry_value source).symm
  obtain ⟨matched,charged⟩ := AddressedSharedPairedWires.vertexUsing_replace vertexEntry confidence source tape accepted
  exact ⟨matched,by omega⟩

private theorem edge_refines (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1 = (AddressedSharedPairedWires.edge confidence source tape).1 ∧
      (edge confidence source tape).2 ≤ (AddressedSharedPairedWires.edge confidence source tape).2+(edgeEntry source).2 := by
  unfold edge
  have accepted := (edge_entry_value source).trans (AddressedCompactFramedWires.edgeEntry_value source).symm
  obtain ⟨matched,charged⟩ := AddressedSharedPairedWires.edgeUsing_replace edgeEntry confidence source tape accepted
  exact ⟨matched,by omega⟩

theorem vertex_value (confidence : Nat) (source tape : Bits) :
    (vertex confidence source tape).1 = (CheckedOriginalWires.vertex confidence source tape).1 :=
  (vertex_refines confidence source tape).1.trans (CheckedOriginalWires.vertex_value confidence source tape).symm

theorem edge_value (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1 = (CheckedOriginalWires.edge confidence source tape).1 :=
  (edge_refines confidence source tape).1.trans (CheckedOriginalWires.edge_value confidence source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertex confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨old,outer⟩ := AddressedSharedPairedWires.vertex_polynomial
  obtain ⟨checked,entry⟩ := vertex_entry_polynomial
  refine ⟨old+checked,fun confidence source tape => ?_⟩
  rw [Polynomial.eval_add]
  have length : source.length ≤ source.length+confidence := Nat.le_add_right _ _
  have prepare := (entry source).trans (PhysicalIntegerRoundingCost.eval_mono checked length)
  exact (vertex_refines confidence source tape).2.trans (Nat.add_le_add (outer confidence source tape) prepare)

theorem edge_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edge confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨old,outer⟩ := AddressedSharedPairedWires.edge_polynomial
  obtain ⟨checked,entry⟩ := edge_entry_polynomial
  refine ⟨old+checked,fun confidence source tape => ?_⟩
  rw [Polynomial.eval_add]
  have length : source.length ≤ source.length+confidence := Nat.le_add_right _ _
  have prepare := (entry source).trans (PhysicalIntegerRoundingCost.eval_mono checked length)
  exact (edge_refines confidence source tape).2.trans (Nat.add_le_add (outer confidence source tape) prepare)

end DirectedFlowCutGap.CheckedOriginalResources
