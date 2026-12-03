import DirectedFlowCutGap.IndexedReservedProfile
import DirectedFlowCutGap.FuelReservedDispatch
import DirectedFlowCutGap.PaidIndexedPackedRom
import DirectedFlowCutGap.UnmeteredDispatchBitCounters
import DirectedFlowCutGap.TotalTypedDispatch

/-! Run the packed instruction stream with the typed collector at the
original threshold. The alternative reserves the dispatch ledger once
from the fuel bound and uses the same checked typed state transitions. -/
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

private abbrev PackedDispatch :=
  Vector (DispatchCore.Instruction 13384) 13384 → Nat → Nat → Bits → Run 13384 × Nat

private def dispatchWithFuelReservation : PackedDispatch :=
  fun table threshold fuel input =>
    FuelReservedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input

private theorem dispatchWithFuelReservation_eq (table : Vector (DispatchCore.Instruction 13384) 13384)
    (threshold fuel : Nat) (input : Bits) :
    (dispatchWithFuelReservation table threshold fuel input).1 =
      (IndexedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input).1 := by
  rw [IndexedCopiedDispatch.run_eq,CachedCopiedDispatch.run_eq]
  exact (FuelReservedDispatch.run_matches table threshold fuel _ input).trans
    (ReservedTypedCollector.run_value table threshold fuel _ input)

private def dispatchWithBinaryCounters : PackedDispatch :=
  fun table threshold fuel input =>
    let executed := UnmeteredDispatchBitCounters.run table threshold (PhysicalSourceDispatch.parseLabel 48) input
    (executed.1,FuelReservedDispatch.budget 13384 threshold fuel+executed.2)

private def execute (driver : PackedDispatch) (loaded : Read (Vector (DispatchCore.Instruction 13384) 13384 × Bits))
    (reserve threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  let reached := Read.bind loaded fun (table, _) =>
    let dispatched := driver table threshold fuel input
    (some dispatched.1,dispatched.2)
  (reached.1,reserve+reached.2)

private theorem execute_value
    (driver : PackedDispatch)
    (driverValue : ∀ table threshold fuel input, (driver table threshold fuel input).1 =
      (IndexedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input).1)
    (loaded : Read (Vector (DispatchCore.Instruction 13384) 13384 × Bits))
    (reserve threshold fuel : Nat) (input : Bits)
    {table : Vector (DispatchCore.Instruction 13384) 13384} {tail : Bits}
    (available : loaded.1 = some (table,tail)) :
    (execute driver loaded reserve threshold fuel input).1 =
      some (CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input).1 := by
  simp only [execute]
  change (loaded >>= fun packet =>
      (some (driver packet.1 threshold fuel input).1,(driver packet.1 threshold fuel input).2)).1 = _
  rw [Read.bind_value,available]
  exact congrArg some ((driverValue table threshold fuel input).trans
    (congrArg Prod.fst (IndexedCopiedDispatch.run_eq table threshold fuel
      (PhysicalSourceDispatch.parseLabel 48) input)))

private def bank := InstructionRom.read 13384 FullPackedRom.source.1

attribute [local irreducible] FullPackedRom.source CanonicalInstructionRom.source InstructionRom.read in
private theorem bank_value : bank.1 = some (PhysicalCanonicalChecked.checkedInstructions,[]) := by
  unfold bank
  rw [FullPackedRom.source_spec]
  exact CanonicalInstructionRom.load_spec.1

def run (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  execute dispatch bank 1820943 threshold fuel input

def runWithFuelReservation (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  execute dispatchWithFuelReservation bank 1820943 threshold fuel input

private def runWithBinaryCounters (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  execute dispatchWithBinaryCounters bank 1820943 threshold fuel input

private theorem execute_agrees_at
    (d₁ d₂ : PackedDispatch) (loaded : Read (Vector (DispatchCore.Instruction 13384) 13384 × Bits))
    (reserve threshold fuel : Nat) (input : Bits)
    (agrees : ∀ table, (d₁ table threshold fuel input).1 = (d₂ table threshold fuel input).1) :
    (execute d₁ loaded reserve threshold fuel input).1 = (execute d₂ loaded reserve threshold fuel input).1 := by
  change (loaded >>= fun packet => (some (d₁ packet.1 threshold fuel input).1,(d₁ packet.1 threshold fuel input).2)).1 =
    (loaded >>= fun packet => (some (d₂ packet.1 threshold fuel input).1,(d₂ packet.1 threshold fuel input).2)).1
  simp only [Read.bind_value,agrees]

set_option maxRecDepth 4096 in
attribute [local irreducible] bank CheckedFuelNatural.make in
theorem runWithBinaryCounters_value (threshold : Nat) (input : Bits) :
    let fuel := (CheckedFuelNatural.make input).1
    (runWithBinaryCounters threshold fuel input).1 = (runWithFuelReservation threshold fuel input).1 := by
  dsimp only
  unfold runWithBinaryCounters runWithFuelReservation
  apply execute_agrees_at
  exact fun table => UnmeteredDispatchBitCounters.run_value table threshold
    (PhysicalSourceDispatch.parseLabel 48) input

attribute [local irreducible] bank CanonicalInstructionRom.run in
private theorem execute_bank_value (driver : PackedDispatch)
    (driverValue : ∀ table threshold fuel input, (driver table threshold fuel input).1 =
      (IndexedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input).1)
    (threshold fuel : Nat) (input : Bits) :
    (execute driver bank 1820943 threshold fuel input).1 =
      (CanonicalInstructionRom.run threshold fuel input).1 := by
  have executed := execute_value driver driverValue bank 1820943 threshold fuel input bank_value
  have canonical := congrArg (fun result : Read (Run 13384) => result.1)
    (CanonicalInstructionRom.run_spec threshold fuel input)
  exact executed.trans canonical.symm

theorem run_value (threshold fuel : Nat) (input : Bits) :
    (run threshold fuel input).1 = (CanonicalInstructionRom.run threshold fuel input).1 :=
  execute_bank_value dispatch dispatch_eq threshold fuel input

theorem runWithFuelReservation_value (threshold fuel : Nat) (input : Bits) :
    (runWithFuelReservation threshold fuel input).1 = (CanonicalInstructionRom.run threshold fuel input).1 :=
  execute_bank_value dispatchWithFuelReservation dispatchWithFuelReservation_eq threshold fuel input

private theorem dispatch_measured (table : Vector (DispatchCore.Instruction 13384) 13384)
    (threshold fuel : Nat) (input : Bits) :
    dispatch table threshold fuel input =
      ReservedTypedCollector.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input := by
  unfold dispatch ReservedTypedCollector.run
  rw [IndexedReservedProfile.slice_eq]
  simp only [MeasuredMemoryDriver.runWith,IndexedReservedProfile.loadIndexed,
    CachedCopiedDispatch.ProgramBank.paid_eq]
  rw [BitProgramTable.install_value]

private theorem execute_fee (driver : PackedDispatch)
    (loaded : Read (Vector (DispatchCore.Instruction 13384) 13384 × Bits))
    (reserve threshold fuel : Nat) (input : Bits)
    {table : Vector (DispatchCore.Instruction 13384) 13384} {tail : Bits}
    (available : loaded.1 = some (table,tail)) :
    (execute driver loaded reserve threshold fuel input).2 =
      reserve + (loaded.2+(driver table threshold fuel input).2) := by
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
  rw [execute_fee dispatch bank _ _ _ _ bank_value,dispatch_measured,Polynomial.eval_add,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_C]
  exact Nat.add_le_add_left (Nat.add_le_add bank_paid (paid fuel (PhysicalSourceDispatch.parseLabel 48) input)) _

attribute [local irreducible] bank PhysicalCanonicalChecked.checkedInstructions in
theorem runWithFuelReservation_covers {threshold : Nat} (positive : 0 < threshold)
    (fuel : Nat) (input : Bits) :
    (run threshold fuel input).2 ≤ (runWithFuelReservation threshold fuel input).2 := by
  unfold run runWithFuelReservation
  rw [execute_fee dispatch bank _ _ _ _ bank_value,dispatch_measured,
    execute_fee dispatchWithFuelReservation bank _ _ _ _ bank_value]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (FuelReservedDispatch.covers PhysicalCanonicalChecked.checkedInstructions positive
      fuel (PhysicalSourceDispatch.parseLabel 48) input) _) _

attribute [local irreducible] bank PhysicalCanonicalChecked.checkedInstructions in
theorem runWithFuelReservation_paid (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ fuel input, (runWithFuelReservation threshold fuel input).2 ≤ p.eval fuel := by
  refine ⟨Polynomial.C 1820943+(Polynomial.C (InstructionRom.readBudget 13384)+
    FuelReservedDispatch.budgetPolynomial 13384 threshold),?_⟩
  intro fuel input
  unfold runWithFuelReservation
  rw [execute_fee dispatchWithFuelReservation bank _ _ _ _ bank_value,Polynomial.eval_add,
    Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_C,FuelReservedDispatch.budget_eval]
  exact Nat.add_le_add_left (Nat.add_le_add_right bank_paid _) _

theorem runWithBinaryCounters_fee (threshold fuel : Nat) (input : Bits) :
    (runWithBinaryCounters threshold fuel input).2 = (runWithFuelReservation threshold fuel input).2 +
      (UnmeteredDispatchBitCounters.run PhysicalCanonicalChecked.checkedInstructions threshold
        (PhysicalSourceDispatch.parseLabel 48) input).2 := by
  unfold runWithBinaryCounters runWithFuelReservation
  rw [execute_fee dispatchWithBinaryCounters bank _ _ _ _ bank_value,
    execute_fee dispatchWithFuelReservation bank _ _ _ _ bank_value]
  simp only [dispatchWithBinaryCounters,dispatchWithFuelReservation,FuelReservedDispatch.run,Nat.add_assoc]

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

def planWithFuelReservation (n threshold : Nat) (input : Bits) : Read (Plan n) :=
  CheckedCanonicalValidated.fromVerifiedRomSource runWithFuelReservation n threshold input

def planWithBinaryCounters (n threshold : Nat) (input : Bits) : Read (Plan n) :=
  CheckedCanonicalValidated.fromVerifiedRomSource runWithBinaryCounters n threshold input

theorem planWithBinaryCounters_matches (n threshold : Nat) (input : Bits) :
    (planWithBinaryCounters n threshold input).1 = (planWithFuelReservation n threshold input).1 :=
  plans_agree runWithBinaryCounters runWithFuelReservation n threshold input
    (runWithBinaryCounters_value threshold input)

private theorem noExtra (out : Read (Run 13384)) : out = (out.1,0+out.2) := by
  cases out
  simp only [Nat.zero_add]

private theorem canonical_spec : CheckedCanonicalValidated.RomDriverSpec CanonicalInstructionRom.run 0 :=
  fun threshold fuel source => noExtra (CanonicalInstructionRom.run threshold fuel source)

attribute [local irreducible] CanonicalInstructionRom.run CheckedFuelNatural.make
  BinaryFractionalGuesses.solveInput CheckedCanonicalValidated.fromVerifiedRomSource in
private theorem plan_from_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (driver : CheckedCanonicalValidated.RomDriver)
    (compares : ∀ fuel input, (driver threshold fuel input).1 = (CanonicalInstructionRom.run threshold fuel input).1)
    (positive : 0 < threshold) :
    (CheckedCanonicalValidated.fromVerifiedRomSource driver n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  have prior := CheckedCanonicalValidated.fromVerifiedRomSource_value CanonicalInstructionRom.run 0
    canonical_spec D positive
  have same := plans_agree driver CanonicalInstructionRom.run n threshold (PhysicalSourceDispatch.input D)
    (compares _ (PhysicalSourceDispatch.input D))
  exact same.trans prior

theorem plan_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (plan n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  plan_from_value D run (run_value threshold) positive

theorem planWithFuelReservation_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (planWithFuelReservation n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  plan_from_value D runWithFuelReservation (runWithFuelReservation_value threshold) positive

private theorem reached_fits {threshold fuel : Nat} {input : Bits} {out : Run 13384}
    (positive : 0 < threshold) (reached : (CanonicalInstructionRom.run threshold fuel input).1 = some out) :
    RelocatedRecordRead.Fits out.state.heap fuel ∧ out.state.registers.d ≤ fuel := by
  rw [CanonicalInstructionRom.run_spec,Option.some.injEq] at reached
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

attribute [local irreducible] CheckedFuelNatural.make readReached PhysicalSourceDispatch.input in
private theorem plan_from_paid {threshold : Nat} (positive : 0 < threshold)
    (driver : CheckedCanonicalValidated.RomDriver)
    (compares : ∀ fuel input, (driver threshold fuel input).1 = (CanonicalInstructionRom.run threshold fuel input).1)
    (measured : ∃ p : Polynomial Nat, ∀ fuel input, (driver threshold fuel input).2 ≤ p.eval fuel) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (CheckedCanonicalValidated.fromVerifiedRomSource driver n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  let cap := PhysicalSourceDispatch.instructionPolynomial+1
  obtain ⟨p,dispatched⟩ := measured
  refine ⟨CheckedFuelNatural.budget+(p.comp cap+
    RelocatedReadPlan.copiedReadWork Polynomial.X cap cap+1),?_⟩
  intro n D
  let source := PhysicalSourceDispatch.input D
  let fuel := (CheckedFuelNatural.make source).1
  let width := source.length
  have dimensions : n ≤ width := by
    simpa only [width,source,PhysicalSourceDispatch.input,SourcePacking.encode] using
      (SourcePacking.input_metrics D.costs D.adjacency D.demands).1
  have bound := readReached_paid n fuel (driver threshold fuel source)
    (fun _ reached => reached_fits positive ((compares fuel source).symm.trans reached))
  have paid := dispatched fuel source
  have allowance : (CheckedFuelNatural.make source).2 ≤ CheckedFuelNatural.budget.eval width :=
    CheckedFuelNatural.make_work source
  have normalized : fuel = cap.eval width := CheckedFuelNatural.make_value source
  have readWork := RelocatedReadPlan.copiedReadWork_mono dimensions
    (le_rfl : fuel ≤ fuel) (le_rfl : fuel ≤ fuel)
  rw [source_fee]
  change (CheckedFuelNatural.make source).2+(readReached n fuel (driver threshold fuel source)).2 ≤
    (CheckedFuelNatural.budget+(p.comp cap+RelocatedReadPlan.copiedReadWork Polynomial.X cap cap+1)).eval width
  simp only [eval_add,eval_one,eval_comp,RelocatedReadPlan.copiedReadWork_eval,eval_X,← normalized]
  omega

theorem plan_paid {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (plan n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length :=
  plan_from_paid positive run (run_value threshold) (run_paid positive)

theorem planWithFuelReservation_paid {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (planWithFuelReservation n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length :=
  plan_from_paid positive runWithFuelReservation (runWithFuelReservation_value threshold)
    (runWithFuelReservation_paid threshold)

theorem planWithBinaryCounters_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (planWithBinaryCounters n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  (planWithBinaryCounters_matches n threshold (PhysicalSourceDispatch.input D)).trans
    (planWithFuelReservation_value D positive)

private theorem readReached_fee (n fuel : Nat) (out next : Read (Run 13384))
    (same : out.1 = next.1) (extra : Nat) (paid : out.2 = next.2+extra) :
    (readReached n fuel out).2 = (readReached n fuel next).2+extra := by
  obtain ⟨arrived,work⟩ := out
  obtain ⟨prior,fee⟩ := next
  dsimp only at same paid
  subst arrived work
  cases prior with
  | none => rfl
  | some r =>
    unfold readReached
    dsimp only
    split <;> omega

theorem planWithBinaryCounters_fee (n threshold : Nat) (input : Bits) :
    (planWithBinaryCounters n threshold input).2 = (planWithFuelReservation n threshold input).2 +
      (UnmeteredDispatchBitCounters.run PhysicalCanonicalChecked.checkedInstructions threshold
        (PhysicalSourceDispatch.parseLabel 48) input).2 := by
  unfold planWithBinaryCounters planWithFuelReservation
  rw [source_fee,source_fee,readReached_fee _ _ _ _ (runWithBinaryCounters_value threshold input) _
    (runWithBinaryCounters_fee threshold _ input),Nat.add_assoc]

theorem planWithBinaryCounters_paid {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (planWithBinaryCounters n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨base,paid⟩ := planWithFuelReservation_paid positive
  refine ⟨base+DispatchSourceCountersAmortized.controlPolynomial,?_⟩
  intro n D
  rw [planWithBinaryCounters_fee,eval_add]
  exact Nat.add_le_add (paid D) (UnmeteredDispatchBitCounters.run_counters_paid
    PhysicalCanonicalChecked.checkedInstructions threshold (PhysicalSourceDispatch.parseLabel 48) _)

attribute [local irreducible] bank PhysicalCanonicalChecked.checkedInstructions PhysicalCanonicalChecked.program in
private theorem certified_bank {packet : Vector (DispatchCore.Instruction 13384) 13384 × Bits}
    (loaded : bank.1 = some packet) : packet.1.get = PhysicalCanonicalChecked.program := by
  have same := Option.some.inj (loaded.symm.trans bank_value)
  have tables : packet.1 = PhysicalCanonicalChecked.checkedInstructions := congrArg Prod.fst same
  exact (congrArg (fun table => table.get) tables).trans PhysicalCanonicalChecked.checkedInstructions_value

private def executeCertified {A B : Type} (loaded : Read A)
    (consume : ∀ packet, loaded.1 = some packet → B) (fee : Nat) : Read B :=
  match observed : loaded.1 with
  | none => (none,1820943+loaded.2)
  | some packet => (some (consume packet observed),1820943+(loaded.2+fee))

private theorem executeCertified_value {A B : Type} (loaded : Read A)
    (consume : ∀ packet, loaded.1 = some packet → B) (fee : Nat) {packet : A}
    (present : loaded.1 = some packet) (expected : B)
    (agrees : ∀ p h, consume p h = expected) :
    executeCertified loaded consume fee = (some expected,1820943+(loaded.2+fee)) := by
  unfold executeCertified
  split
  · rename_i absent
    rw [present] at absent
    contradiction
  · rw [agrees]

private def runWithProvedTermination {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : Bits) (isInput : source = PhysicalSourceDispatch.input D)
    (fuel : Nat) : Read (Run 13384) :=
  executeCertified bank
    (fun packet loaded => TotalTypedDispatch.withTable D positive source isInput packet.1 (certified_bank loaded))
    (FuelReservedDispatch.budget 13384 threshold fuel)

private theorem execute_found (driver : PackedDispatch)
    (loaded : Read (Vector (DispatchCore.Instruction 13384) 13384 × Bits))
    (reserve threshold fuel : Nat) (input : Bits) {table : Vector (DispatchCore.Instruction 13384) 13384}
    {rest : Bits} (present : loaded.1 = some (table,rest)) :
    (execute driver loaded reserve threshold fuel input).1 = some (driver table threshold fuel input).1 := by
  change (loaded >>= fun packet => (some (driver packet.1 threshold fuel input).1,
    (driver packet.1 threshold fuel input).2)).1 = _
  simp only [Read.bind_value,present,Option.bind_some]

attribute [local irreducible] bank PhysicalCanonicalChecked.checkedInstructions FuelReservedDispatch.run in
private theorem reserved_shape (threshold fuel : Nat) (source : Bits) :
    runWithFuelReservation threshold fuel source =
      (some (FuelReservedDispatch.run PhysicalCanonicalChecked.checkedInstructions threshold fuel
        (PhysicalSourceDispatch.parseLabel 48) source).1,
        1820943+(bank.2+FuelReservedDispatch.budget 13384 threshold fuel)) := by
  unfold runWithFuelReservation
  apply Prod.ext
  · exact execute_found dispatchWithFuelReservation bank _ _ _ _ bank_value
  · rw [execute_fee dispatchWithFuelReservation bank _ _ _ _ bank_value]
    simp only [dispatchWithFuelReservation,FuelReservedDispatch.run]

set_option maxRecDepth 4096 in
attribute [local irreducible] bank PhysicalCanonicalChecked.checkedInstructions PhysicalCanonicalChecked.program
  PhysicalCanonicalChecked.run CheckedFuelNatural.make PhysicalSourceDispatch.steps PhysicalSourceDispatch.input
  FuelReservedDispatch.run in
private theorem runWithProvedTermination_shape {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) (fuel : Nat) :
    runWithProvedTermination D positive source isInput fuel =
      (some (PhysicalCanonicalChecked.run threshold D),1820943+(bank.2+FuelReservedDispatch.budget 13384 threshold fuel)) := by
  unfold runWithProvedTermination
  exact executeCertified_value bank _ _ bank_value _
    (fun packet loaded => TotalTypedDispatch.withTable_value D positive source isInput packet.1 (certified_bank loaded))

attribute [local irreducible] PhysicalCanonicalChecked.checkedInstructions PhysicalCanonicalChecked.program
  PhysicalCanonicalChecked.run CheckedFuelNatural.make PhysicalSourceDispatch.steps PhysicalSourceDispatch.input in
private theorem reserved_source_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    (FuelReservedDispatch.run PhysicalCanonicalChecked.checkedInstructions threshold (CheckedFuelNatural.make source).1
      (PhysicalSourceDispatch.parseLabel 48) source).1 = PhysicalCanonicalChecked.run threshold D := by
  rw [isInput]
  have enough : PhysicalSourceDispatch.steps D+1 ≤ (CheckedFuelNatural.make (PhysicalSourceDispatch.input D)).1 := by
    rw [CheckedFuelNatural.make_value,eval_add,eval_one]
    exact Nat.add_le_add_right (PhysicalSourceDispatch.steps_polynomial D) 1
  unfold FuelReservedDispatch.run
  dsimp only
  rw [PhysicalCanonicalChecked.checkedInstructions_value]
  exact CheckedLargerFuel.dispatch_value D positive enough

attribute [local irreducible] bank PhysicalCanonicalChecked.checkedInstructions PhysicalCanonicalChecked.run
  CheckedFuelNatural.make FuelReservedDispatch.run in
private theorem runWithProvedTermination_matches {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    let fuel := (CheckedFuelNatural.make source).1
    runWithProvedTermination D positive source isInput fuel = runWithFuelReservation threshold fuel source := by
  dsimp only
  rw [runWithProvedTermination_shape,reserved_shape,reserved_source_value D positive source isInput]

def planWithProvedTermination {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    Read (Plan n) :=
  CheckedCanonicalValidated.fromVerifiedRomSource
    (fun _ fuel _ => runWithProvedTermination D positive source isInput fuel) n threshold source

private theorem plans_match (d₁ d₂ : CheckedCanonicalValidated.RomDriver)
    (n threshold : Nat) (input : Bits)
    (same : d₁ threshold (CheckedFuelNatural.make input).1 input =
      d₂ threshold (CheckedFuelNatural.make input).1 input) :
    CheckedCanonicalValidated.fromVerifiedRomSource d₁ n threshold input =
      CheckedCanonicalValidated.fromVerifiedRomSource d₂ n threshold input := by
  apply Prod.ext
  · rw [decode_eq,decode_eq,same]
  · rw [source_fee,source_fee,same]

attribute [local irreducible] CheckedFuelNatural.make runWithProvedTermination runWithFuelReservation in
theorem planWithProvedTermination_matches {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    planWithProvedTermination D positive source isInput = planWithFuelReservation n threshold source :=
  plans_match _ _ n threshold source (runWithProvedTermination_matches D positive source isInput)

theorem planWithProvedTermination_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    (planWithProvedTermination D positive source isInput).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  rw [planWithProvedTermination_matches,isInput]
  exact planWithFuelReservation_value D positive

theorem planWithProvedTermination_paid {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n)
      (source : Bits) (isInput : source = PhysicalSourceDispatch.input D),
      (planWithProvedTermination D positive source isInput).2 ≤ p.eval source.length := by
  obtain ⟨p,paid⟩ := planWithFuelReservation_paid positive
  refine ⟨p,?_⟩
  intro n D source isInput
  rw [planWithProvedTermination_matches,isInput]
  exact paid D

end DirectedFlowCutGap.ReservedPackedRom
