import DirectedFlowCutGap.CheckedSetupComposition
import DirectedFlowCutGap.CheckedOriginalWires

/-! Both literal original inputs with either binary-indexed dispatch
or the copied-record interpretation in the fractional phase. -/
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

private opaque copiedRunner : PlanRunner :=
  ⟨fun D => CheckedSetupComposition.copied CheckedOriginalWires.threshold D,
    fun D => CheckedSetupComposition.copied_value D (by decide),
    CheckedSetupComposition.copied_polynomial CheckedOriginalWires.threshold⟩

namespace PlanRunner

def vertexEntry (solver : PlanRunner) : Bits → Read (Σ n, VertexData n) :=
  AddressedFractionalEntry.vertexWithReader AddressedCompactSourceInput.vertex solver.run

def edgeEntry (solver : PlanRunner) : Bits → Read (Σ n, EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader AddressedCompactSourceInput.edge solver.run

attribute [local irreducible] AddressedFractionalEntry.vertexWithReader AddressedFractionalEntry.edgeWithReader
  AddressedCompactSourceInput.vertex AddressedCompactSourceInput.edge

theorem vertex_entry_value (solver : PlanRunner) (source : Bits) :
    (vertexEntry solver source).1 = (EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec := by
  unfold vertexEntry
  exact AddressedFractionalEntry.vertexWithReader_value AddressedCompactSourceInput.vertex
    AddressedCompactSourceInput.vertex_value solver.run solver.returns source

theorem edge_entry_value (solver : PlanRunner) (source : Bits) :
    (edgeEntry solver source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec := by
  unfold edgeEntry
  exact AddressedFractionalEntry.edgeWithReader_value AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value solver.run solver.returns source

theorem vertex_entry_polynomial (solver : PlanRunner) : ∃ p : Polynomial Nat, ∀ source : Bits,
    (vertexEntry solver source).2 ≤ p.eval source.length := by
  unfold vertexEntry
  exact AddressedFractionalEntry.vertexWithReader_polynomial AddressedCompactSourceInput.vertex
    AddressedCompactSourceInput.vertex_value AddressedCompactSourceInput.validationPolynomial
    vertexParserWork solver.run solver.budget

theorem edge_entry_polynomial (solver : PlanRunner) : ∃ p : Polynomial Nat, ∀ source : Bits,
    (edgeEntry solver source).2 ≤ p.eval source.length := by
  unfold edgeEntry
  exact AddressedFractionalEntry.edgeWithReader_polynomial AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value AddressedCompactSourceInput.validationPolynomial
    edgeParserWork solver.run solver.budget

def vertex (solver : PlanRunner) (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsing (vertexEntry solver) confidence source tape

def edge (solver : PlanRunner) (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsing (edgeEntry solver) confidence source tape

private theorem vertex_replaced (solver : PlanRunner) (confidence : Nat) (source tape : Bits) :
    (vertex solver confidence source tape).1 = (AddressedSharedPairedWires.vertex confidence source tape).1 ∧
      (vertex solver confidence source tape).2 ≤ (AddressedSharedPairedWires.vertex confidence source tape).2+
        (vertexEntry solver source).2 := by
  unfold vertex
  have parsed := (vertex_entry_value solver source).trans (AddressedCompactFramedWires.vertexEntry_value source).symm
  obtain ⟨same,paid⟩ := AddressedSharedPairedWires.vertexUsing_replace (vertexEntry solver) confidence source tape parsed
  exact ⟨same,by omega⟩

private theorem edge_replaced (solver : PlanRunner) (confidence : Nat) (source tape : Bits) :
    (edge solver confidence source tape).1 = (AddressedSharedPairedWires.edge confidence source tape).1 ∧
      (edge solver confidence source tape).2 ≤ (AddressedSharedPairedWires.edge confidence source tape).2+
        (edgeEntry solver source).2 := by
  unfold edge
  have parsed := (edge_entry_value solver source).trans (AddressedCompactFramedWires.edgeEntry_value source).symm
  obtain ⟨same,paid⟩ := AddressedSharedPairedWires.edgeUsing_replace (edgeEntry solver) confidence source tape parsed
  exact ⟨same,by omega⟩

theorem vertex_value (solver : PlanRunner) (confidence : Nat) (source tape : Bits) :
    (vertex solver confidence source tape).1 = (CheckedOriginalWires.vertex confidence source tape).1 :=
  (vertex_replaced solver confidence source tape).1.trans (CheckedOriginalWires.vertex_value confidence source tape).symm

theorem edge_value (solver : PlanRunner) (confidence : Nat) (source tape : Bits) :
    (edge solver confidence source tape).1 = (CheckedOriginalWires.edge confidence source tape).1 :=
  (edge_replaced solver confidence source tape).1.trans (CheckedOriginalWires.edge_value confidence source tape).symm

theorem vertex_polynomial (solver : PlanRunner) : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertex solver confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨old,outer⟩ := AddressedSharedPairedWires.vertex_polynomial
  obtain ⟨new,inside⟩ := vertex_entry_polynomial solver
  refine ⟨old+new,fun confidence source tape => ?_⟩
  rw [Polynomial.eval_add]
  have frame := (inside source).trans (PhysicalIntegerRoundingCost.eval_mono new (Nat.le_add_right source.length confidence))
  exact (vertex_replaced solver confidence source tape).2.trans (Nat.add_le_add (outer confidence source tape) frame)

theorem edge_polynomial (solver : PlanRunner) : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edge solver confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨old,outer⟩ := AddressedSharedPairedWires.edge_polynomial
  obtain ⟨new,inside⟩ := edge_entry_polynomial solver
  refine ⟨old+new,fun confidence source tape => ?_⟩
  rw [Polynomial.eval_add]
  have frame := (inside source).trans (PhysicalIntegerRoundingCost.eval_mono new (Nat.le_add_right source.length confidence))
  exact (edge_replaced solver confidence source tape).2.trans (Nat.add_le_add (outer confidence source tape) frame)

end PlanRunner

def vertexEntry : Bits → Read (Σ n, VertexData n) := runner.vertexEntry

def edgeEntry : Bits → Read (Σ n, EdgeData n) := runner.edgeEntry

theorem vertex_entry_value (source : Bits) :
    (vertexEntry source).1 = (EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec :=
  runner.vertex_entry_value source

theorem edge_entry_value (source : Bits) :
    (edgeEntry source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec :=
  runner.edge_entry_value source

theorem vertex_entry_polynomial : ∃ p : Polynomial Nat, ∀ source : Bits,
    (vertexEntry source).2 ≤ p.eval source.length :=
  runner.vertex_entry_polynomial

theorem edge_entry_polynomial : ∃ p : Polynomial Nat, ∀ source : Bits,
    (edgeEntry source).2 ≤ p.eval source.length :=
  runner.edge_entry_polynomial

def vertex (confidence : Nat) (source tape : Bits) : Read VertexOutput := runner.vertex confidence source tape

def edge (confidence : Nat) (source tape : Bits) : Read EdgeOutput := runner.edge confidence source tape

theorem vertex_value (confidence : Nat) (source tape : Bits) :
    (vertex confidence source tape).1 = (CheckedOriginalWires.vertex confidence source tape).1 :=
  runner.vertex_value confidence source tape

theorem edge_value (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1 = (CheckedOriginalWires.edge confidence source tape).1 :=
  runner.edge_value confidence source tape

theorem vertex_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertex confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  runner.vertex_polynomial

theorem edge_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edge confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  runner.edge_polynomial

def vertexCopied (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  copiedRunner.vertex confidence source tape

def edgeCopied (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  copiedRunner.edge confidence source tape

theorem vertexCopied_value (confidence : Nat) (source tape : Bits) :
    (vertexCopied confidence source tape).1 = (CheckedOriginalWires.vertex confidence source tape).1 :=
  copiedRunner.vertex_value confidence source tape

theorem edgeCopied_value (confidence : Nat) (source tape : Bits) :
    (edgeCopied confidence source tape).1 = (CheckedOriginalWires.edge confidence source tape).1 :=
  copiedRunner.edge_value confidence source tape

theorem vertexCopied_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertexCopied confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  copiedRunner.vertex_polynomial

theorem edgeCopied_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeCopied confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  copiedRunner.edge_polynomial

end DirectedFlowCutGap.ValidatedOriginalWires
