import DirectedFlowCutGap.ReservedPackedRom
import DirectedFlowCutGap.HeapSizedFractionalPlan

/-! Keep the input and output formats and the selected cut of the indexed
packed edge solver, using the typed checked collector with either reservation ledger. -/
namespace DirectedFlowCutGap.ReservedPackedEdge

open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open AddressedFractionalEntry (EdgeData)
open AddressedFractionalWires (EdgeOutput)
open PhysicalCoverReader (Plan)
open Polynomial

private structure PlanReader where
  read : (n : Nat) → (D : BinaryFractionalGuesses.Input n) → (source : Bits) →
    source = PhysicalSourceDispatch.input D → Read (Plan n)
  correct : ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    (read n D (PhysicalSourceDispatch.input D) rfl).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1)
  paid : ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    (read n D (PhysicalSourceDispatch.input D) rfl).2 ≤ p.eval (PhysicalSourceDispatch.input D).length

private theorem threshold_pos : 0 < CheckedOriginalWires.threshold :=
  Nat.zero_lt_succ 1048575

private def collectedPlan : PlanReader where
  read := fun n _ source _ => ReservedPackedRom.plan n CheckedOriginalWires.threshold source
  correct := fun D => ReservedPackedRom.plan_value D threshold_pos
  paid := ReservedPackedRom.plan_paid threshold_pos

private def reservedPlan : PlanReader where
  read := fun n _ source _ => ReservedPackedRom.planWithFuelReservation n CheckedOriginalWires.threshold source
  correct := fun D => ReservedPackedRom.planWithFuelReservation_value D threshold_pos
  paid := ReservedPackedRom.planWithFuelReservation_paid threshold_pos

private def binaryCounterPlan : PlanReader where
  read := fun n _ source _ => ReservedPackedRom.planWithBinaryCounters n CheckedOriginalWires.threshold source
  correct := fun D => ReservedPackedRom.planWithBinaryCounters_value D threshold_pos
  paid := ReservedPackedRom.planWithBinaryCounters_paid threshold_pos

private def totalPlan : PlanReader where
  read := fun _ D source isInput => ReservedPackedRom.planWithProvedTermination D threshold_pos source isInput
  correct := fun D => ReservedPackedRom.planWithProvedTermination_value D threshold_pos _ rfl
  paid := by
    obtain ⟨p,bound⟩ := ReservedPackedRom.planWithProvedTermination_paid threshold_pos
    exact ⟨p,fun D => bound D _ rfl⟩

private def heapSizedPlan : PlanReader where
  read := fun _ D source isInput => HeapSizedFractionalPlan.paid D threshold_pos source isInput
  correct := fun D => HeapSizedFractionalPlan.paid_value D threshold_pos _ rfl
  paid := by
    obtain ⟨p,bound⟩ := HeapSizedFractionalPlan.paid_polynomial threshold_pos
    exact ⟨p,fun D => bound D _ rfl⟩

private def runner (reader : PlanReader) {n : Nat} (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  let framed := BinarySourceSerialization.run D
  let read := reader.read n D framed.1 (BinarySourceSerialization.run_value D)
  (read.1,framed.2+read.2)

set_option maxRecDepth 4096 in
attribute [local irreducible] BinarySourceSerialization.run BinaryFractionalGuesses.solveInput in
private theorem runner_value (reader : PlanReader) {n : Nat} (D : BinaryFractionalGuesses.Input n) :
    (runner reader D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  have same (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
      (reader.read n D source isInput).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
    subst source
    exact reader.correct D
  exact same _ (BinarySourceSerialization.run_value D)

private def entry (plan : PlanReader) (source : Bits) : Read (Σ n, EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader AddressedCompactSourceInput.edge (runner plan) source

private theorem entry_agrees (plan : PlanReader) (source : Bits) :
    (entry plan source).1 = (AddressedBinaryPlanWires.edgeEntry source).1 :=
  (AddressedFractionalEntry.edgeWithReader_value AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value (runner plan) (runner_value plan) source).trans
      (AddressedBinaryPlanWires.edgeEntry_value source).symm

private def typed (plan : PlanReader) (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection (entry plan) (entry_agrees plan) confidence source tape

private theorem typed_eq (plan : PlanReader) (confidence : Nat) (source tape : Bits) :
    (typed plan confidence source tape).1 =
      (ValidatedOriginalWires.edgeWithVerifiedRom PaidIndexedPackedRom.run 1820943
        PaidIndexedPackedRom.driverSpec confidence source tape).1 := by
  have joined :=
    (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines (entry plan) (entry_agrees plan)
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

private def edgeWith (plan : PlanReader) (confidence : Nat) (source tape : Bits) : Read Bits :=
  let result := typed plan confidence source tape
  match result.1 with
  | none => (none,result.2+4)
  | some out =>
    let frame := MeasuredPairedOutputCodec.edge out
    (some frame.1,result.2+frame.2+4)

def edge (confidence : Nat) (source tape : Bits) : Read Bits :=
  edgeWith collectedPlan confidence source tape

def edgeWithFuelReservation (confidence : Nat) (source tape : Bits) : Read Bits :=
  edgeWith reservedPlan confidence source tape

def edgeWithBinaryCounters (confidence : Nat) (source tape : Bits) : Read Bits :=
  edgeWith binaryCounterPlan confidence source tape

def edgeWithProvedTermination (confidence : Nat) (source tape : Bits) : Read Bits :=
  edgeWith totalPlan confidence source tape

/-- Use the terminal-only checked dispatcher and read the reached plan
with the live heap extent as its traversal budget. -/
def edgeWithHeapSizedTerminal (confidence : Nat) (source tape : Bits) : Read Bits :=
  edgeWith heapSizedPlan confidence source tape

private theorem edgeWith_bits (plan : PlanReader) (confidence : Nat) (source tape : Bits) :
    (edgeWith plan confidence source tape).1 = (PaidIndexedPackedRom.edge confidence source tape).1 := by
  change (edgeWith plan confidence source tape).1 =
    (SerializedOriginalOutput.edgeWithVerifiedRom PaidIndexedPackedRom.run 1820943
      PaidIndexedPackedRom.driverSpec confidence source tape).1
  simp only [edgeWith,SerializedOriginalOutput.edgeWithVerifiedRom,typed_eq]
  generalize ValidatedOriginalWires.edgeWithVerifiedRom PaidIndexedPackedRom.run 1820943
    PaidIndexedPackedRom.driverSpec confidence source tape = prior
  obtain ⟨out,fee⟩ := prior
  cases out <;> rfl

theorem edge_bits (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1 = (PaidIndexedPackedRom.edge confidence source tape).1 :=
  edgeWith_bits collectedPlan confidence source tape

theorem edgeWithFuelReservation_bits (confidence : Nat) (source tape : Bits) :
    (edgeWithFuelReservation confidence source tape).1 = (edge confidence source tape).1 :=
  (edgeWith_bits reservedPlan confidence source tape).trans (edge_bits confidence source tape).symm

theorem edgeWithBinaryCounters_bits (confidence : Nat) (source tape : Bits) :
    (edgeWithBinaryCounters confidence source tape).1 = (edgeWithFuelReservation confidence source tape).1 :=
  (edgeWith_bits binaryCounterPlan confidence source tape).trans (edgeWith_bits reservedPlan confidence source tape).symm

theorem edgeWithProvedTermination_bits (confidence : Nat) (source tape : Bits) :
    (edgeWithProvedTermination confidence source tape).1 = (edgeWithFuelReservation confidence source tape).1 :=
  (edgeWith_bits totalPlan confidence source tape).trans (edgeWith_bits reservedPlan confidence source tape).symm

theorem edgeWithHeapSizedTerminal_bits (confidence : Nat) (source tape : Bits) :
    (edgeWithHeapSizedTerminal confidence source tape).1 = (edgeWithProvedTermination confidence source tape).1 :=
  (edgeWith_bits heapSizedPlan confidence source tape).trans (edgeWith_bits totalPlan confidence source tape).symm

private theorem runner_paid (plan : PlanReader) : ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    (runner plan D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨p,paid⟩ := plan.paid
  refine ⟨BinarySourceSerialization.budget X+p,?_⟩
  intro n D
  simp only [eval_add,BinarySourceSerialization.budget_eval,eval_X]
  have src := BinarySourceSerialization.run_paid D
  have measured (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
      (plan.read n D source isInput).2 ≤ p.eval (PhysicalSourceDispatch.input D).length := by
    subst source
    exact paid D
  exact Nat.add_le_add src (measured _ (BinarySourceSerialization.run_value D))

private theorem entry_paid (plan : PlanReader) : ∃ p : Polynomial Nat, ∀ source, (entry plan source).2 ≤ p.eval source.length := by
  unfold entry
  exact AddressedFractionalEntry.edgeWithReader_polynomial AddressedCompactSourceInput.edge
    AddressedCompactSourceInput.edge_value AddressedCompactSourceInput.validationPolynomial
    (fun source => by
      rw [AddressedCompactSourceInput.validationPolynomial_eval]
      exact AddressedCompactSourceInput.edge_paid source) (runner plan) (runner_paid plan)

private theorem typed_paid (plan : PlanReader) : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (typed plan confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection_polynomial (entry plan) (entry_agrees plan) (entry_paid plan)

private theorem frame_size (plan : PlanReader) (confidence : Nat) (source tape : Bits) {result : EdgeOutput}
    (observed : (typed plan confidence source tape).1 = some result) : result.1 ≤ source.length := by
  have agrees :=
    (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines (entry plan) (entry_agrees plan)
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

private theorem edgeWith_paid (plan : PlanReader) : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWith plan confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨p,work⟩ := typed_paid plan
  refine ⟨p + MeasuredPairedOutputCodec.budget X + 4, fun confidence source tape => ?_⟩
  have stage := work confidence source tape
  simp only [eval_add,MeasuredPairedOutputCodec.budget_eval,eval_X,eval_ofNat]
  unfold edgeWith
  dsimp only
  cases h : (typed plan confidence source tape).1 with
  | none => dsimp only; omega
  | some out =>
    have emit := (MeasuredPairedOutputCodec.edge_paid out).trans
      (MeasuredPairedOutputCodec.budget_mono
        ((frame_size plan confidence source tape h).trans (Nat.le_add_right source.length confidence)))
    dsimp only
    omega

theorem edge_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edge confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  edgeWith_paid collectedPlan

theorem edgeWithFuelReservation_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWithFuelReservation confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  edgeWith_paid reservedPlan

theorem edgeWithBinaryCounters_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWithBinaryCounters confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  edgeWith_paid binaryCounterPlan

theorem edgeWithProvedTermination_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWithProvedTermination confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  edgeWith_paid totalPlan

theorem edgeWithHeapSizedTerminal_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edgeWithHeapSizedTerminal confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  edgeWith_paid heapSizedPlan

end DirectedFlowCutGap.ReservedPackedEdge
