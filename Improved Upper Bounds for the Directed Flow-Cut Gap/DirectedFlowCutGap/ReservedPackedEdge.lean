import DirectedFlowCutGap.ReservedPackedRom

/-! Keep the input and output formats and the selected cut of the indexed
packed edge solver, using the typed checked collector and its reservation. -/
namespace DirectedFlowCutGap.ReservedPackedEdge

open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open AddressedFractionalEntry (EdgeData)
open AddressedFractionalWires (EdgeOutput)
open PhysicalCoverReader (Plan)
open Polynomial

private def applyPlan {n : Nat} (runner : Bits → Read (Plan n)) (framed : Bits × Nat) :
    Read (Plan n) :=
  let reached := runner framed.1
  (reached.1,framed.2+reached.2)

private theorem applyPlan_value {n : Nat} (runner : Bits → Read (Plan n)) (framed : Bits × Nat)
    (original : Bits) (same : framed.1 = original) :
    (applyPlan runner framed).1 = (runner original).1 := by
  unfold applyPlan
  rw [same]

private def runner {n : Nat} (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  applyPlan (ReservedPackedRom.plan n CheckedOriginalWires.threshold) (BinarySourceSerialization.run D)

private theorem threshold_pos : 0 < CheckedOriginalWires.threshold :=
  Nat.zero_lt_succ 1048575

set_option maxRecDepth 4096 in
attribute [local irreducible] ReservedPackedRom.plan BinarySourceSerialization.run
  BinaryFractionalGuesses.solveInput in
private theorem runner_value {n : Nat} (D : BinaryFractionalGuesses.Input n) :
    (runner D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  have exactRunner := applyPlan_value (ReservedPackedRom.plan n CheckedOriginalWires.threshold)
    (BinarySourceSerialization.run D) (PhysicalSourceDispatch.input D) (BinarySourceSerialization.run_value D)
  have planned := ReservedPackedRom.plan_value D threshold_pos
  exact exactRunner.trans planned

private def entry (source : Bits) : Read (Σ n, EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader AddressedCompactSourceInput.edge runner source

private theorem entry_agrees (source : Bits) :
    (entry source).1 = (AddressedBinaryPlanWires.edgeEntry source).1 :=
  (AddressedFractionalEntry.edgeWithReader_value AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value runner runner_value source).trans
      (AddressedBinaryPlanWires.edgeEntry_value source).symm

private def typed (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection entry entry_agrees confidence source tape

private theorem typed_eq (confidence : Nat) (source tape : Bits) :
    (typed confidence source tape).1 =
      (ValidatedOriginalWires.edgeWithVerifiedRom PaidIndexedPackedRom.run 1820943
        PaidIndexedPackedRom.driverSpec confidence source tape).1 := by
  have joined :=
    (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines entry entry_agrees
      confidence source tape).1.trans
        (AddressedSampleFramePairedWires.edgeWithSharedProjectionControls_value confidence source tape)
  have legacy := ValidatedOriginalWires.edgeWithVerifiedRom_value
    PaidIndexedPackedRom.run 1820943 PaidIndexedPackedRom.driverSpec confidence source tape
  have before := ValidatedOriginalWires.edgeWithWrittenInstructionRom_refines confidence source tape
  have rom := ValidatedOriginalWires.edgeWithInstructionRom_refines confidence source tape
  have rows := ValidatedOriginalWires.edgeWithMachineRows_value confidence source tape
  have packed := (legacy.trans before.1).trans (rom.1.trans rows)
  have addressed := (CheckedOriginalWires.edge_value confidence source tape).trans
    (AddressedSharedPairedWires.edge_refines confidence source tape).1
  exact joined.trans (packed.trans addressed).symm

def edge (confidence : Nat) (source tape : Bits) : Read Bits :=
  let result := typed confidence source tape
  match result.1 with
  | none => (none,result.2+4)
  | some out =>
    let frame := MeasuredPairedOutputCodec.edge out
    (some frame.1,result.2+frame.2+4)

theorem edge_bits (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1 = (PaidIndexedPackedRom.edge confidence source tape).1 := by
  change (edge confidence source tape).1 =
    (SerializedOriginalOutput.edgeWithVerifiedRom PaidIndexedPackedRom.run 1820943
      PaidIndexedPackedRom.driverSpec confidence source tape).1
  simp only [edge,SerializedOriginalOutput.edgeWithVerifiedRom,typed_eq]
  generalize ValidatedOriginalWires.edgeWithVerifiedRom PaidIndexedPackedRom.run 1820943
    PaidIndexedPackedRom.driverSpec confidence source tape = prior
  obtain ⟨out,fee⟩ := prior
  cases out <;> rfl

private theorem runner_paid : ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    (runner D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨p,paid⟩ := ReservedPackedRom.plan_paid threshold_pos
  refine ⟨BinarySourceSerialization.budget X+p,?_⟩
  intro n D
  simp only [eval_add,BinarySourceSerialization.budget_eval,eval_X]
  have src := BinarySourceSerialization.run_paid D
  have measured :
      (ReservedPackedRom.plan n CheckedOriginalWires.threshold (BinarySourceSerialization.run D).1).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
    rw [BinarySourceSerialization.run_value]
    exact paid D
  exact Nat.add_le_add src measured

private theorem entry_paid : ∃ p : Polynomial Nat, ∀ source, (entry source).2 ≤ p.eval source.length := by
  unfold entry
  exact AddressedFractionalEntry.edgeWithReader_polynomial AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value AddressedCompactSourceInput.validationPolynomial
    (fun source => by
      rw [AddressedCompactSourceInput.validationPolynomial_eval]
      exact AddressedCompactSourceInput.edge_paid source) runner runner_paid

private theorem typed_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (typed confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection_polynomial entry entry_agrees entry_paid

private theorem frame_size (confidence : Nat) (source tape : Bits) {result : EdgeOutput}
    (observed : (typed confidence source tape).1 = some result) : result.1 ≤ source.length := by
  have agrees :=
    (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines entry entry_agrees
      confidence source tape).1.trans
        (AddressedSampleFramePairedWires.edgeWithSharedProjectionControls_value confidence source tape)
  have whole := agrees.symm.trans observed
  rw [AddressedPairedEdge.run,Read.bind_value,AddressedCompactSourceInput.edge_value] at whole
  obtain ⟨⟨n,D⟩,parsed,agrees'⟩ := Option.bind_eq_some_iff.mp whole
  obtain ⟨_,_,same⟩ := Option.map_eq_some_iff.mp agrees'
  have dimension := (ChargedSourceAssembly.edge_dimensions
    ((ChargedSourceAssembly.edge_value source).trans parsed)).1
  rw [← congrArg Sigma.fst same]
  exact dimension

theorem edge_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edge confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨p,work⟩ := typed_paid
  refine ⟨p + MeasuredPairedOutputCodec.budget X + 4, fun confidence source tape => ?_⟩
  have stage := work confidence source tape
  simp only [eval_add,MeasuredPairedOutputCodec.budget_eval,eval_X,eval_ofNat]
  unfold edge
  dsimp only
  cases h : (typed confidence source tape).1 with
  | none => dsimp only; omega
  | some out =>
    have emit := (MeasuredPairedOutputCodec.edge_paid out).trans
      (MeasuredPairedOutputCodec.budget_mono
        ((frame_size confidence source tape h).trans (Nat.le_add_right source.length confidence)))
    dsimp only
    omega

end DirectedFlowCutGap.ReservedPackedEdge
