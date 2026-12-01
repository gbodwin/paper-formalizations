import DirectedFlowCutGap.CheckedSetupComposition
import DirectedFlowCutGap.CheckedOriginalWires

/-! Both literal original inputs with the binary-indexed dispatch
interpretation in the fractional phase. -/
namespace DirectedFlowCutGap.ValidatedOriginalWires

open PhysicalCoverAccess (Read)
open BinaryArithmetic (Bits)
open AddressedFractionalEntry (Runner VertexData EdgeData)
open AddressedFractionalWires (VertexOutput EdgeOutput)

private structure PlanRunner where
  run : Runner
  returns : ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    (run D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1)
  budget : ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    (run D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length

private opaque runner : PlanRunner :=
  ⟨fun D => CheckedSetupComposition.validated CheckedOriginalWires.threshold D,
    fun D => CheckedSetupComposition.validated_value D (by decide),
    CheckedSetupComposition.validated_polynomial CheckedOriginalWires.threshold⟩

private theorem vertexParserWork (source : Bits) :
    (AddressedCompactSourceInput.vertex source).2 ≤ AddressedCompactSourceInput.validationPolynomial.eval source.length := by
  rw [AddressedCompactSourceInput.validationPolynomial_eval]
  exact AddressedCompactSourceInput.vertex_paid source

private theorem edgeParserWork (source : Bits) :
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
    AddressedCompactSourceInput.vertex_value runner.run runner.returns source

theorem edge_entry_value (source : Bits) :
    (edgeEntry source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec := by
  unfold edgeEntry
  exact AddressedFractionalEntry.edgeWithReader_value AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value runner.run runner.returns source

theorem vertex_entry_polynomial : ∃ p : Polynomial Nat, ∀ source : Bits,
    (vertexEntry source).2 ≤ p.eval source.length := by
  unfold vertexEntry
  exact AddressedFractionalEntry.vertexWithReader_polynomial AddressedCompactSourceInput.vertex
    AddressedCompactSourceInput.vertex_value AddressedCompactSourceInput.validationPolynomial
    vertexParserWork runner.run runner.budget

theorem edge_entry_polynomial : ∃ p : Polynomial Nat, ∀ source : Bits,
    (edgeEntry source).2 ≤ p.eval source.length := by
  unfold edgeEntry
  exact AddressedFractionalEntry.edgeWithReader_polynomial AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value AddressedCompactSourceInput.validationPolynomial
    edgeParserWork runner.run runner.budget

def vertex (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsing vertexEntry confidence source tape

def edge (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsing edgeEntry confidence source tape

private theorem vertex_replaced (confidence : Nat) (source tape : Bits) :
    (vertex confidence source tape).1 = (AddressedSharedPairedWires.vertex confidence source tape).1 ∧
      (vertex confidence source tape).2 ≤ (AddressedSharedPairedWires.vertex confidence source tape).2+
        (vertexEntry source).2 := by
  unfold vertex
  have parsed := (vertex_entry_value source).trans (AddressedCompactFramedWires.vertexEntry_value source).symm
  obtain ⟨same,paid⟩ := AddressedSharedPairedWires.vertexUsing_replace vertexEntry confidence source tape parsed
  exact ⟨same,by omega⟩

private theorem edge_replaced (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1 = (AddressedSharedPairedWires.edge confidence source tape).1 ∧
      (edge confidence source tape).2 ≤ (AddressedSharedPairedWires.edge confidence source tape).2+
        (edgeEntry source).2 := by
  unfold edge
  have parsed := (edge_entry_value source).trans (AddressedCompactFramedWires.edgeEntry_value source).symm
  obtain ⟨same,paid⟩ := AddressedSharedPairedWires.edgeUsing_replace edgeEntry confidence source tape parsed
  exact ⟨same,by omega⟩

theorem vertex_value (confidence : Nat) (source tape : Bits) :
    (vertex confidence source tape).1 = (CheckedOriginalWires.vertex confidence source tape).1 :=
  (vertex_replaced confidence source tape).1.trans (CheckedOriginalWires.vertex_value confidence source tape).symm

theorem edge_value (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1 = (CheckedOriginalWires.edge confidence source tape).1 :=
  (edge_replaced confidence source tape).1.trans (CheckedOriginalWires.edge_value confidence source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertex confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨old,outer⟩ := AddressedSharedPairedWires.vertex_polynomial
  obtain ⟨new,inside⟩ := vertex_entry_polynomial
  refine ⟨old+new,fun confidence source tape => ?_⟩
  rw [Polynomial.eval_add]
  have frame := (inside source).trans (PhysicalIntegerRoundingCost.eval_mono new (Nat.le_add_right source.length confidence))
  exact (vertex_replaced confidence source tape).2.trans (Nat.add_le_add (outer confidence source tape) frame)

theorem edge_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edge confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨old,outer⟩ := AddressedSharedPairedWires.edge_polynomial
  obtain ⟨new,inside⟩ := edge_entry_polynomial
  refine ⟨old+new,fun confidence source tape => ?_⟩
  rw [Polynomial.eval_add]
  have frame := (inside source).trans (PhysicalIntegerRoundingCost.eval_mono new (Nat.le_add_right source.length confidence))
  exact (edge_replaced confidence source tape).2.trans (Nat.add_le_add (outer confidence source tape) frame)

end DirectedFlowCutGap.ValidatedOriginalWires
