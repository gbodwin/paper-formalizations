import DirectedFlowCutGap.IndexedReservedProfile
import DirectedFlowCutGap.PaidIndexedPackedRom

/-! Run the packed instruction stream with the typed collector at the
original threshold and retain a conservative collection reservation. -/
namespace DirectedFlowCutGap.ReservedPackedRom

open BinaryArithmetic (Bits)
open DispatchCore (Run)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open Polynomial

private def dispatch (table : Vector (DispatchCore.Instruction 13384) 13384)
    (threshold fuel : Nat) (input : Bits) : Run 13384 × Nat :=
  let loaded := IndexedReservedProfile.loadIndexed table
  let state := DispatchCore.initial (PhysicalSourceDispatch.parseLabel 48) input
  IndexedReservedProfile.slice loaded.1 threshold fuel (⟨state,.fuel,[],0⟩,loaded.2)

private theorem dispatch_eq (table : Vector (DispatchCore.Instruction 13384) 13384)
    (threshold fuel : Nat) (input : Bits) :
    (dispatch table threshold fuel input).1 =
      (IndexedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input).1 := by
  unfold dispatch
  rw [IndexedReservedProfile.slice_eq,MeasuredMemoryDriver.drive_value,
    IndexedCopiedDispatch.run_eq,CachedCopiedDispatch.run_eq,CopiedMemoryDispatch.run_value]
  rfl

private def execute (loaded : Read (Vector (DispatchCore.Instruction 13384) 13384 × Bits))
    (reserve threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  let reached := Read.bind loaded fun (table, _) =>
    let dispatched := dispatch table threshold fuel input
    (some dispatched.1,dispatched.2)
  (reached.1,reserve+reached.2)

private theorem execute_value
    (loaded : Read (Vector (DispatchCore.Instruction 13384) 13384 × Bits))
    (reserve threshold fuel : Nat) (input : Bits)
    {table : Vector (DispatchCore.Instruction 13384) 13384} {tail : Bits}
    (available : loaded.1 = some (table,tail)) :
    (execute loaded reserve threshold fuel input).1 =
      some (CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input).1 := by
  simp only [execute]
  change (loaded >>= fun packet =>
      (some (dispatch packet.1 threshold fuel input).1,(dispatch packet.1 threshold fuel input).2)).1 = _
  rw [Read.bind_value,available]
  exact congrArg some ((dispatch_eq table threshold fuel input).trans
    (congrArg Prod.fst (IndexedCopiedDispatch.run_eq table threshold fuel
      (PhysicalSourceDispatch.parseLabel 48) input)))

private def bank := InstructionRom.read 13384 FullPackedRom.source.1

attribute [local irreducible] FullPackedRom.source CanonicalInstructionRom.source InstructionRom.read in
private theorem bank_value : bank.1 = some (PhysicalCanonicalChecked.checkedInstructions,[]) := by
  unfold bank
  rw [FullPackedRom.source_spec]
  exact CanonicalInstructionRom.load_spec.1

def run (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  execute bank 1820943 threshold fuel input

attribute [local irreducible] bank CanonicalInstructionRom.run in
theorem run_value (threshold fuel : Nat) (input : Bits) :
    (run threshold fuel input).1 = (CanonicalInstructionRom.run threshold fuel input).1 := by
  have executed := execute_value bank 1820943 threshold fuel input bank_value
  have canonical := congrArg (fun result : Read (Run 13384) => result.1)
    (CanonicalInstructionRom.run_spec threshold fuel input)
  exact executed.trans canonical.symm

private theorem dispatch_measured (table : Vector (DispatchCore.Instruction 13384) 13384)
    (threshold fuel : Nat) (input : Bits) :
    dispatch table threshold fuel input =
      ReservedTypedCollector.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input := by
  unfold dispatch ReservedTypedCollector.run
  rw [IndexedReservedProfile.slice_eq]
  simp only [MeasuredMemoryDriver.runWith,IndexedReservedProfile.loadIndexed,
    CachedCopiedDispatch.ProgramBank.paid_eq]
  rw [BitProgramTable.install_value]

private theorem execute_fee
    (loaded : Read (Vector (DispatchCore.Instruction 13384) 13384 × Bits))
    (reserve threshold fuel : Nat) (input : Bits)
    {table : Vector (DispatchCore.Instruction 13384) 13384} {tail : Bits}
    (available : loaded.1 = some (table,tail)) :
    (execute loaded reserve threshold fuel input).2 =
      reserve + (loaded.2+(dispatch table threshold fuel input).2) := by
  unfold execute Read.bind
  rw [available]

attribute [local irreducible] FullPackedRom.source CanonicalInstructionRom.source InstructionRom.read in
private theorem bank_paid : bank.2 ≤ InstructionRom.readBudget 13384 := by
  unfold bank
  rw [FullPackedRom.source_spec]
  exact CanonicalInstructionRom.load_spec.2

attribute [local irreducible] bank PhysicalCanonicalChecked.checkedInstructions in
theorem run_paid {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel input, (run threshold fuel input).2 ≤ p.eval fuel := by
  obtain ⟨p,paid⟩ := ReservedTypedCollector.run_paid PhysicalCanonicalChecked.checkedInstructions positive
  refine ⟨Polynomial.C 1820943+(Polynomial.C (InstructionRom.readBudget 13384)+p),?_⟩
  intro fuel input
  unfold run
  rw [execute_fee bank _ _ _ _ bank_value,dispatch_measured,Polynomial.eval_add,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_C]
  exact Nat.add_le_add_left (Nat.add_le_add bank_paid (paid fuel (PhysicalSourceDispatch.parseLabel 48) input)) _

private def decoded (n fuel : Nat) (reached : Option (Run 13384)) : Option (Plan n) :=
  match reached with
  | none => none
  | some out =>
    if out.reason = .halt then
      (RelocatedReadPlan.readCached n out.state.heap fuel out.state.registers.d).1
    else none

private def readReached (n fuel : Nat) (run : Read (Run 13384)) : Read (Plan n) :=
  match run.1 with
  | none => (none,run.2)
  | some out =>
    if out.reason = .halt then
      let result := RelocatedReadPlan.readCached n out.state.heap fuel out.state.registers.d
      (result.1,run.2+result.2+1)
    else (none,run.2+1)

private theorem decode_eq (driver : CheckedCanonicalValidated.RomDriver) (n threshold : Nat)
    (source : Bits) :
    (CheckedCanonicalValidated.fromVerifiedRomSource driver n threshold source).1 =
      decoded n (CheckedFuelNatural.make source).1
        (driver threshold (CheckedFuelNatural.make source).1 source).1 := by
  let fuel := (CheckedFuelNatural.make source).1
  change (readReached n fuel (driver threshold fuel source)).1 =
    decoded n fuel (driver threshold fuel source).1
  generalize driver threshold fuel source = arrived
  obtain ⟨result,fee⟩ := arrived
  cases result with
  | none => rfl
  | some out =>
    unfold readReached decoded
    dsimp only
    split <;> rfl

private theorem plans_agree (d₁ d₂ : CheckedCanonicalValidated.RomDriver)
    (n threshold : Nat) (input : Bits)
    (same : (d₁ threshold (CheckedFuelNatural.make input).1 input).1 =
      (d₂ threshold (CheckedFuelNatural.make input).1 input).1) :
    (CheckedCanonicalValidated.fromVerifiedRomSource d₁ n threshold input).1 =
      (CheckedCanonicalValidated.fromVerifiedRomSource d₂ n threshold input).1 := by
  rw [decode_eq,decode_eq,same]

def plan (n threshold : Nat) (input : Bits) : Read (Plan n) :=
  CheckedCanonicalValidated.fromVerifiedRomSource run n threshold input

private theorem noExtra (out : Read (Run 13384)) : out = (out.1,0+out.2) := by
  cases out
  simp only [Nat.zero_add]

private theorem canonical_spec : CheckedCanonicalValidated.RomDriverSpec CanonicalInstructionRom.run 0 :=
  fun threshold fuel source => noExtra (CanonicalInstructionRom.run threshold fuel source)

attribute [local irreducible] run CanonicalInstructionRom.run CheckedFuelNatural.make
  BinaryFractionalGuesses.solveInput CheckedCanonicalValidated.fromVerifiedRomSource in
theorem plan_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (plan n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  have prior := CheckedCanonicalValidated.fromVerifiedRomSource_value CanonicalInstructionRom.run 0
    canonical_spec D positive
  have same := plans_agree run CanonicalInstructionRom.run n threshold (PhysicalSourceDispatch.input D)
    (run_value threshold _ (PhysicalSourceDispatch.input D))
  exact same.trans prior

private theorem reached_fits {threshold fuel : Nat} {input : Bits} {out : Run 13384}
    (positive : 0 < threshold) (reached : (run threshold fuel input).1 = some out) :
    RelocatedRecordRead.Fits out.state.heap fuel ∧ out.state.registers.d ≤ fuel := by
  rw [run_value,CanonicalInstructionRom.run_spec,Option.some.injEq] at reached
  rw [← reached,CachedCopiedDispatch.run_eq,CopiedMemoryDispatch.run_value]
  rw [PhysicalCanonicalChecked.checkedInstructions_value]
  let pc := PhysicalSourceDispatch.parseLabel 48
  let program := PhysicalCanonicalChecked.program
  let done := CheckedCompactDispatch.run program threshold fuel (DispatchCore.initial pc input)
  have space := (CheckedCompactFootprint.initial_run_space program threshold fuel pc input).1
  have safe := CheckedDispatchWidths.drive_safe program positive fuel
    (Or.inl (CheckedEmptyHeapStart.initial_cold pc input)) [] 0
  change CheckedDispatchWidths.Safe done.state at safe
  obtain ⟨roots,_,fields⟩ := CheckedDispatchWidths.fitted safe space
  exact ⟨⟨space,fields⟩,Nat.le_of_lt_succ (roots .r3)⟩

private theorem readReached_paid (n fuel : Nat) (out : Read (Run 13384))
    (well : ∀ r, out.1 = some r →
      RelocatedRecordRead.Fits r.state.heap fuel ∧ r.state.registers.d ≤ fuel) :
    (readReached n fuel out).2 ≤ out.2+RelocatedReadPlan.copiedReadWork n fuel fuel+1 := by
  obtain ⟨found,fee⟩ := out
  cases found with
  | none => unfold readReached; dsimp only; omega
  | some r =>
    have ⟨fits,address⟩ := well r rfl
    have scan := RelocatedReadPlan.readCopied_work n fits fuel address
    rw [← RelocatedReadPlan.readCached_eq] at scan
    unfold readReached
    dsimp only
    split <;> dsimp only <;> omega

private theorem source_fee (driver : CheckedCanonicalValidated.RomDriver) (n threshold : Nat)
    (source : Bits) :
    (CheckedCanonicalValidated.fromVerifiedRomSource driver n threshold source).2 =
      (CheckedFuelNatural.make source).2+
        (readReached n (CheckedFuelNatural.make source).1
          (driver threshold (CheckedFuelNatural.make source).1 source)).2 := rfl

attribute [local irreducible] CheckedFuelNatural.make run readReached PhysicalSourceDispatch.input in
theorem plan_paid {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (plan n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  let cap := PhysicalSourceDispatch.instructionPolynomial+1
  obtain ⟨p,dispatched⟩ := run_paid (threshold := threshold) positive
  refine ⟨CheckedFuelNatural.budget+(p.comp cap+
    RelocatedReadPlan.copiedReadWork Polynomial.X cap cap+1),?_⟩
  intro n D
  let source := PhysicalSourceDispatch.input D
  let fuel := (CheckedFuelNatural.make source).1
  let width := source.length
  have dimensions : n ≤ width := by
    simpa only [width,source,PhysicalSourceDispatch.input,SourcePacking.encode] using
      (SourcePacking.input_metrics D.costs D.adjacency D.demands).1
  have bound := readReached_paid n fuel (run threshold fuel source)
    (fun _ reached => reached_fits positive reached)
  have paid := dispatched fuel source
  have allowance : (CheckedFuelNatural.make source).2 ≤ CheckedFuelNatural.budget.eval width :=
    CheckedFuelNatural.make_work source
  have normalized : fuel = cap.eval width := CheckedFuelNatural.make_value source
  have readWork := RelocatedReadPlan.copiedReadWork_mono dimensions
    (le_rfl : fuel ≤ fuel) (le_rfl : fuel ≤ fuel)
  unfold plan
  rw [source_fee]
  change (CheckedFuelNatural.make source).2+(readReached n fuel (run threshold fuel source)).2 ≤
    (CheckedFuelNatural.budget+(p.comp cap+RelocatedReadPlan.copiedReadWork Polynomial.X cap cap+1)).eval width
  simp only [eval_add,eval_one,eval_comp,RelocatedReadPlan.copiedReadWork_eval,eval_X,← normalized]
  omega

end DirectedFlowCutGap.ReservedPackedRom
