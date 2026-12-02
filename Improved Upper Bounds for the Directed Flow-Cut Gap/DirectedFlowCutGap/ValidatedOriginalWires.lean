import DirectedFlowCutGap.AddressedSampleFramePairedWires
import DirectedFlowCutGap.AddressedRowClosurePairedWires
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

open AddressedRowClosurePairedWires (run run_observe run_accounted run_polynomial)

def vertexFramed (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsingAddressedFrames run copiedRunner.vertexEntry confidence source tape

def edgeFramed (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsingAddressedFrames run copiedRunner.edgeEntry confidence source tape

private theorem vertexFramed_refines :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (vertexFramed confidence source tape).1 = (vertexCopied confidence source tape).1 ∧
      (vertexFramed confidence source tape).2 ≤
        (vertexCopied confidence source tape).2+p.eval (source.length+confidence) := by
  let entry := copiedRunner.vertexEntry
  have sound := copiedRunner.vertex_entry_value
  obtain ⟨frames, frameFit⟩ := AddressedSharedPairedWires.vertexUsingAddressedFrames_refines
    run run_accounted run_polynomial entry sound
  obtain ⟨rounds, roundFit⟩ := AddressedPackedVertexWire.vertexUsing_polynomial
    run run_accounted run_polynomial entry sound copiedRunner.vertex_entry_polynomial
  refine ⟨frames+frames+rounds+rounds, fun confidence source tape => ?_⟩
  have layout := frameFit confidence source tape
  have selected := AddressedSharedPairedWires.vertexUsingRounding_refines
    run run_observe entry sound rounds roundFit confidence source tape
  simp only [vertexFramed,vertexCopied,PlanRunner.vertex,Polynomial.eval_add]
  change _ = (AddressedSharedPairedWires.vertexUsing entry confidence source tape).1 ∧ _ ≤ _
  dsimp only [entry] at layout selected ⊢
  exact ⟨layout.1.trans selected.1,by omega⟩

private theorem edgeFramed_refines :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (edgeFramed confidence source tape).1 = (edgeCopied confidence source tape).1 ∧
      (edgeFramed confidence source tape).2 ≤
        (edgeCopied confidence source tape).2+p.eval (source.length+confidence) := by
  let entry := copiedRunner.edgeEntry
  have sound := copiedRunner.edge_entry_value
  obtain ⟨frames, frameFit⟩ := AddressedSharedPairedWires.edgeUsingAddressedFrames_refines
    run run_accounted run_polynomial entry sound
  obtain ⟨rounds, roundFit⟩ := AddressedPackedEdgeWire.edgeUsing_polynomial
    run run_accounted run_polynomial entry sound copiedRunner.edge_entry_polynomial
  refine ⟨frames+frames+rounds+rounds, fun confidence source tape => ?_⟩
  have layout := frameFit confidence source tape
  have selected := AddressedSharedPairedWires.edgeUsingRounding_refines
    run run_observe entry sound rounds roundFit confidence source tape
  simp only [edgeFramed,edgeCopied,PlanRunner.edge,Polynomial.eval_add]
  change _ = (AddressedSharedPairedWires.edgeUsing entry confidence source tape).1 ∧ _ ≤ _
  dsimp only [entry] at layout selected ⊢
  exact ⟨layout.1.trans selected.1,by omega⟩

theorem vertexFramed_value (confidence : Nat) (source tape : Bits) :
    (vertexFramed confidence source tape).1 = (CheckedOriginalWires.vertex confidence source tape).1 := by
  obtain ⟨_, refines⟩ := vertexFramed_refines
  exact (refines confidence source tape).1.trans (vertexCopied_value confidence source tape)

theorem edgeFramed_value (confidence : Nat) (source tape : Bits) :
    (edgeFramed confidence source tape).1 = (CheckedOriginalWires.edge confidence source tape).1 := by
  obtain ⟨_, refines⟩ := edgeFramed_refines
  exact (refines confidence source tape).1.trans (edgeCopied_value confidence source tape)

theorem vertexFramed_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertexFramed confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨base,paid⟩ := vertexCopied_polynomial
  obtain ⟨added,refines⟩ := vertexFramed_refines
  refine ⟨base+added,fun confidence source tape => ?_⟩
  rw [Polynomial.eval_add]
  exact (refines confidence source tape).2.trans (Nat.add_le_add_right (paid confidence source tape) _)

theorem edgeFramed_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeFramed confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨base,paid⟩ := edgeCopied_polynomial
  obtain ⟨added,refines⟩ := edgeFramed_refines
  refine ⟨base+added,fun confidence source tape => ?_⟩
  rw [Polynomial.eval_add]
  exact (refines confidence source tape).2.trans (Nat.add_le_add_right (paid confidence source tape) _)

private theorem copiedVertexAccepted (source : Bits) :
    (copiedRunner.vertexEntry source).1 = (AddressedBinaryPlanWires.vertexEntry source).1 :=
  (copiedRunner.vertex_entry_value source).trans (AddressedBinaryPlanWires.vertexEntry_value source).symm

private theorem copiedEdgeAccepted (source : Bits) :
    (copiedRunner.edgeEntry source).1 = (AddressedBinaryPlanWires.edgeEntry source).1 :=
  (copiedRunner.edge_entry_value source).trans (AddressedBinaryPlanWires.edgeEntry_value source).symm

/-- Use the copied fractional entry with the addressed machine for sample
and cover rows, projections, and final price comparison. -/
def vertexWithMachineRows (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection copiedRunner.vertexEntry copiedVertexAccepted
    confidence source tape

def edgeWithMachineRows (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection copiedRunner.edgeEntry copiedEdgeAccepted
    confidence source tape

theorem vertexWithMachineRows_value (confidence : Nat) (source tape : Bits) :
    (vertexWithMachineRows confidence source tape).1 = (CheckedOriginalWires.vertex confidence source tape).1 := by
  have entry := (AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines
    copiedRunner.vertexEntry copiedVertexAccepted confidence source tape).1
  have prior := (CheckedOriginalWires.vertex_value confidence source tape).trans
    (AddressedSharedPairedWires.vertex_refines confidence source tape).1
  exact entry.trans ((AddressedSampleFramePairedWires.vertexWithSharedProjectionControls_value
    confidence source tape).trans prior.symm)

theorem edgeWithMachineRows_value (confidence : Nat) (source tape : Bits) :
    (edgeWithMachineRows confidence source tape).1 = (CheckedOriginalWires.edge confidence source tape).1 := by
  have entry := (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines
    copiedRunner.edgeEntry copiedEdgeAccepted confidence source tape).1
  have prior := (CheckedOriginalWires.edge_value confidence source tape).trans
    (AddressedSharedPairedWires.edge_refines confidence source tape).1
  exact entry.trans ((AddressedSampleFramePairedWires.edgeWithSharedProjectionControls_value
    confidence source tape).trans prior.symm)

theorem vertexWithMachineRows_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertexWithMachineRows confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection_polynomial copiedRunner.vertexEntry
    copiedVertexAccepted copiedRunner.vertex_entry_polynomial

theorem edgeWithMachineRows_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWithMachineRows confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection_polynomial copiedRunner.edgeEntry
    copiedEdgeAccepted copiedRunner.edge_entry_polynomial


private opaque romRunner : PlanRunner :=
  ⟨fun D => CheckedSetupComposition.withInstructionRom CheckedOriginalWires.threshold D,
    fun D => CheckedSetupComposition.withInstructionRom_value D (by decide),
    CheckedSetupComposition.withInstructionRom_polynomial CheckedOriginalWires.threshold⟩

private theorem romVertexAccepted (source : Bits) :
    (romRunner.vertexEntry source).1 = (AddressedBinaryPlanWires.vertexEntry source).1 :=
  (romRunner.vertex_entry_value source).trans (AddressedBinaryPlanWires.vertexEntry_value source).symm

private theorem romEdgeAccepted (source : Bits) :
    (romRunner.edgeEntry source).1 = (AddressedBinaryPlanWires.edgeEntry source).1 :=
  (romRunner.edge_entry_value source).trans (AddressedBinaryPlanWires.edgeEntry_value source).symm

def vertexWithInstructionRom (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection romRunner.vertexEntry romVertexAccepted
    confidence source tape

def edgeWithInstructionRom (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection romRunner.edgeEntry romEdgeAccepted
    confidence source tape

theorem vertexWithInstructionRom_refines (confidence : Nat) (source tape : Bits) :
    let before := vertexWithMachineRows confidence source tape
    let after := vertexWithInstructionRom confidence source tape
    after.1 = before.1 ∧ after.2 + (copiedRunner.vertexEntry source).2 = before.2 + (romRunner.vertexEntry source).2 := by
  have prior := AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines copiedRunner.vertexEntry
    copiedVertexAccepted confidence source tape
  have installed := AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines romRunner.vertexEntry
    romVertexAccepted confidence source tape
  dsimp only at prior installed ⊢
  unfold vertexWithMachineRows vertexWithInstructionRom
  exact ⟨installed.1.trans prior.1.symm, by omega⟩

theorem edgeWithInstructionRom_refines (confidence : Nat) (source tape : Bits) :
    let before := edgeWithMachineRows confidence source tape
    let after := edgeWithInstructionRom confidence source tape
    after.1 = before.1 ∧ after.2 + (copiedRunner.edgeEntry source).2 = before.2 + (romRunner.edgeEntry source).2 := by
  have prior := AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines copiedRunner.edgeEntry
    copiedEdgeAccepted confidence source tape
  have installed := AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines romRunner.edgeEntry
    romEdgeAccepted confidence source tape
  dsimp only at prior installed ⊢
  unfold edgeWithMachineRows edgeWithInstructionRom
  exact ⟨installed.1.trans prior.1.symm, by omega⟩

theorem vertexWithInstructionRom_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertexWithInstructionRom confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection_polynomial romRunner.vertexEntry
    romVertexAccepted romRunner.vertex_entry_polynomial

theorem edgeWithInstructionRom_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWithInstructionRom confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection_polynomial romRunner.edgeEntry
    romEdgeAccepted romRunner.edge_entry_polynomial

private opaque writtenRomRunner : PlanRunner :=
  ⟨fun D => CheckedSetupComposition.withWrittenInstructionRom CheckedOriginalWires.threshold D,
    fun D => CheckedSetupComposition.withWrittenInstructionRom_value D (by decide),
    CheckedSetupComposition.withWrittenInstructionRom_polynomial CheckedOriginalWires.threshold⟩

private theorem writtenRomVertexAccepted (source : Bits) :
    (writtenRomRunner.vertexEntry source).1 = (AddressedBinaryPlanWires.vertexEntry source).1 :=
  (writtenRomRunner.vertex_entry_value source).trans (AddressedBinaryPlanWires.vertexEntry_value source).symm

private theorem writtenRomEdgeAccepted (source : Bits) :
    (writtenRomRunner.edgeEntry source).1 = (AddressedBinaryPlanWires.edgeEntry source).1 :=
  (writtenRomRunner.edge_entry_value source).trans (AddressedBinaryPlanWires.edgeEntry_value source).symm

def vertexWithWrittenInstructionRom (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection writtenRomRunner.vertexEntry writtenRomVertexAccepted
    confidence source tape

def edgeWithWrittenInstructionRom (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection writtenRomRunner.edgeEntry writtenRomEdgeAccepted
    confidence source tape

theorem vertexWithWrittenInstructionRom_refines (confidence : Nat) (source tape : Bits) :
    let prior := vertexWithInstructionRom confidence source tape
    let written := vertexWithWrittenInstructionRom confidence source tape
    written.1 = prior.1 ∧ written.2 + (romRunner.vertexEntry source).2 =
      prior.2 + (writtenRomRunner.vertexEntry source).2 := by
  have prior := AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines romRunner.vertexEntry
    romVertexAccepted confidence source tape
  have after := AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines writtenRomRunner.vertexEntry
    writtenRomVertexAccepted confidence source tape
  dsimp only at prior after ⊢
  unfold vertexWithInstructionRom vertexWithWrittenInstructionRom
  exact ⟨after.1.trans prior.1.symm, by omega⟩

theorem edgeWithWrittenInstructionRom_refines (confidence : Nat) (source tape : Bits) :
    let prior := edgeWithInstructionRom confidence source tape
    let written := edgeWithWrittenInstructionRom confidence source tape
    written.1 = prior.1 ∧ written.2 + (romRunner.edgeEntry source).2 =
      prior.2 + (writtenRomRunner.edgeEntry source).2 := by
  have prior := AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines romRunner.edgeEntry
    romEdgeAccepted confidence source tape
  have after := AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines writtenRomRunner.edgeEntry
    writtenRomEdgeAccepted confidence source tape
  dsimp only at prior after ⊢
  unfold edgeWithInstructionRom edgeWithWrittenInstructionRom
  exact ⟨after.1.trans prior.1.symm, by omega⟩

theorem vertexWithWrittenInstructionRom_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertexWithWrittenInstructionRom confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection_polynomial writtenRomRunner.vertexEntry
    writtenRomVertexAccepted writtenRomRunner.vertex_entry_polynomial

theorem edgeWithWrittenInstructionRom_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWithWrittenInstructionRom confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection_polynomial writtenRomRunner.edgeEntry
    writtenRomEdgeAccepted writtenRomRunner.edge_entry_polynomial

private opaque streamedRomRunner : PlanRunner :=
  ⟨fun D => CheckedSetupComposition.withStreamedInstructionRom CheckedOriginalWires.threshold D,
    fun D => CheckedSetupComposition.withStreamedInstructionRom_value D (by decide),
    CheckedSetupComposition.withStreamedInstructionRom_polynomial CheckedOriginalWires.threshold⟩

private theorem streamedRomVertexAccepted (source : Bits) :
    (streamedRomRunner.vertexEntry source).1 = (AddressedBinaryPlanWires.vertexEntry source).1 :=
  (streamedRomRunner.vertex_entry_value source).trans (AddressedBinaryPlanWires.vertexEntry_value source).symm

private theorem streamedRomEdgeAccepted (source : Bits) :
    (streamedRomRunner.edgeEntry source).1 = (AddressedBinaryPlanWires.edgeEntry source).1 :=
  (streamedRomRunner.edge_entry_value source).trans (AddressedBinaryPlanWires.edgeEntry_value source).symm

def vertexWithStreamedInstructionRom (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection streamedRomRunner.vertexEntry streamedRomVertexAccepted
    confidence source tape

def edgeWithStreamedInstructionRom (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection streamedRomRunner.edgeEntry streamedRomEdgeAccepted
    confidence source tape

theorem vertexWithStreamedInstructionRom_value (confidence : Nat) (source tape : Bits) :
    (vertexWithStreamedInstructionRom confidence source tape).1 =
      (vertexWithWrittenInstructionRom confidence source tape).1 :=
  (AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines streamedRomRunner.vertexEntry
    streamedRomVertexAccepted confidence source tape).1.trans
      (AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines writtenRomRunner.vertexEntry
        writtenRomVertexAccepted confidence source tape).1.symm

theorem edgeWithStreamedInstructionRom_value (confidence : Nat) (source tape : Bits) :
    (edgeWithStreamedInstructionRom confidence source tape).1 =
      (edgeWithWrittenInstructionRom confidence source tape).1 :=
  (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines streamedRomRunner.edgeEntry
    streamedRomEdgeAccepted confidence source tape).1.trans
      (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines writtenRomRunner.edgeEntry
        writtenRomEdgeAccepted confidence source tape).1.symm

theorem vertexWithStreamedInstructionRom_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertexWithStreamedInstructionRom confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection_polynomial streamedRomRunner.vertexEntry
    streamedRomVertexAccepted streamedRomRunner.vertex_entry_polynomial

theorem edgeWithStreamedInstructionRom_polynomial : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWithStreamedInstructionRom confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection_polynomial streamedRomRunner.edgeEntry
    streamedRomEdgeAccepted streamedRomRunner.edge_entry_polynomial

private def verifiedRomRunner (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) : PlanRunner :=
  ⟨fun D => CheckedSetupComposition.withVerifiedRom driver fee agrees CheckedOriginalWires.threshold D,
    fun D => CheckedSetupComposition.withVerifiedRom_value driver fee agrees D (by decide),
    CheckedSetupComposition.withVerifiedRom_polynomial driver fee agrees CheckedOriginalWires.threshold⟩

private theorem verifiedRomVertexAccepted (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) (source : Bits) :
    ((verifiedRomRunner driver fee agrees).vertexEntry source).1 =
      (AddressedBinaryPlanWires.vertexEntry source).1 :=
  ((verifiedRomRunner driver fee agrees).vertex_entry_value source).trans
    (AddressedBinaryPlanWires.vertexEntry_value source).symm

private theorem verifiedRomEdgeAccepted (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) (source : Bits) :
    ((verifiedRomRunner driver fee agrees).edgeEntry source).1 =
      (AddressedBinaryPlanWires.edgeEntry source).1 :=
  ((verifiedRomRunner driver fee agrees).edge_entry_value source).trans
    (AddressedBinaryPlanWires.edgeEntry_value source).symm

def vertexWithVerifiedRom (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee)
    (confidence : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection (verifiedRomRunner driver fee agrees).vertexEntry
    (verifiedRomVertexAccepted driver fee agrees) confidence source tape

def edgeWithVerifiedRom (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee)
    (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection (verifiedRomRunner driver fee agrees).edgeEntry
    (verifiedRomEdgeAccepted driver fee agrees) confidence source tape

theorem vertexWithVerifiedRom_value (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) (confidence : Nat) (source tape : Bits) :
    (vertexWithVerifiedRom driver fee agrees confidence source tape).1 =
      (vertexWithWrittenInstructionRom confidence source tape).1 :=
  (AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines
    (verifiedRomRunner driver fee agrees).vertexEntry (verifiedRomVertexAccepted driver fee agrees)
    confidence source tape).1.trans
      (AddressedSampleFramePairedWires.vertexUsingSharedProjection_refines writtenRomRunner.vertexEntry
        writtenRomVertexAccepted confidence source tape).1.symm

theorem edgeWithVerifiedRom_value (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) (confidence : Nat) (source tape : Bits) :
    (edgeWithVerifiedRom driver fee agrees confidence source tape).1 =
      (edgeWithWrittenInstructionRom confidence source tape).1 :=
  (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines
    (verifiedRomRunner driver fee agrees).edgeEntry (verifiedRomEdgeAccepted driver fee agrees)
    confidence source tape).1.trans
      (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines writtenRomRunner.edgeEntry
        writtenRomEdgeAccepted confidence source tape).1.symm

theorem vertexWithVerifiedRom_polynomial (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (vertexWithVerifiedRom driver fee agrees confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.vertexUsingSharedProjection_polynomial (verifiedRomRunner driver fee agrees).vertexEntry
    (verifiedRomVertexAccepted driver fee agrees) (verifiedRomRunner driver fee agrees).vertex_entry_polynomial

theorem edgeWithVerifiedRom_polynomial (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (edgeWithVerifiedRom driver fee agrees confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection_polynomial (verifiedRomRunner driver fee agrees).edgeEntry
    (verifiedRomEdgeAccepted driver fee agrees) (verifiedRomRunner driver fee agrees).edge_entry_polynomial

end DirectedFlowCutGap.ValidatedOriginalWires
