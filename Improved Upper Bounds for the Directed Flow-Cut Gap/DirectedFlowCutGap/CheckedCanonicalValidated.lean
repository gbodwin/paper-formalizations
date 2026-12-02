import DirectedFlowCutGap.StreamedCanonicalInstructionRom
import DirectedFlowCutGap.MeasuredCanonicalRomWriter
import DirectedFlowCutGap.CanonicalInstructionRom
import DirectedFlowCutGap.CachedCopiedDispatch
import DirectedFlowCutGap.CheckedValidatedDispatch
import DirectedFlowCutGap.CheckedFuelRun
import DirectedFlowCutGap.CopiedMemoryDispatch

/-! Run the real fractional instruction table with the combined collector
and layout validator, and decode its full terminal plan. -/
namespace DirectedFlowCutGap.CheckedCanonicalValidated

open DispatchCore PhysicalCoverAccess PhysicalCoverReader Polynomial
open BinaryArithmetic (Bits)

private def table := PhysicalCanonicalChecked.checkedInstructions

private def run (threshold fuel : Nat) (source : Bits) : Run 13384 × Nat :=
  CheckedValidatedDispatch.runBits table threshold fuel (PhysicalSourceDispatch.parseLabel 48) source

private theorem run_value (threshold fuel : Nat) (source : Bits) :
    (run threshold fuel source).1 =
      CheckedCompactDispatch.run PhysicalCanonicalChecked.program threshold fuel
        (initial (PhysicalSourceDispatch.parseLabel 48) source) := by
  unfold run CheckedValidatedDispatch.runBits
  rw [CheckedValidatedDispatch.driveBits_value]
  change CheckedCompactionLayout.drive table.get (CheckedCompactDispatch.propose threshold) fuel
    (initial (PhysicalSourceDispatch.parseLabel 48) source) [] 0 =
      CheckedCompactDispatch.run PhysicalCanonicalChecked.program threshold fuel
        (initial (PhysicalSourceDispatch.parseLabel 48) source)
  rw [show table.get = PhysicalCanonicalChecked.program from PhysicalCanonicalChecked.checkedInstructions_value]
  rfl

private def decode (n fuel : Nat) (out : Run 13384 × Nat) : Read (Plan n) :=
  if out.1.reason = .halt then
    let finished := RelocatedReadPlan.readMeasured n out.1.state.heap fuel out.1.state.registers.d
    (finished.1,out.2+finished.2+1)
  else (none,out.2+1)

private theorem decode_value (n fuel : Nat) (out : Run 13384 × Nat) :
    (decode n fuel out).1 =
      if out.1.reason = .halt then
        RelocatedReadPlan.read n out.1.state.heap fuel out.1.state.registers.d
      else none := by
  unfold decode
  split
  · exact RelocatedReadPlan.readMeasured_value _ _ _ _
  · rfl

private theorem decode_work (n fuel : Nat) (out : Run 13384 × Nat) :
    (decode n fuel out).2 ≤ out.2+RelocatedReadPlan.readWork n fuel+1 := by
  unfold decode
  split
  · exact Nat.add_le_add_right (Nat.add_le_add_left (RelocatedReadPlan.readMeasured_work n
      out.1.state.heap fuel out.1.state.registers.d) out.2) 1
  · exact Nat.add_le_add_right (Nat.le_add_right _ _) 1

def fromFuel (n threshold fuel : Nat) (source : Bits) : Read (Plan n) :=
  decode n fuel (run threshold fuel source)

private theorem fromFuel_value (n threshold fuel : Nat) (source : Bits) :
    let reached := CheckedCompactDispatch.run PhysicalCanonicalChecked.program threshold fuel
      (initial (PhysicalSourceDispatch.parseLabel 48) source)
    (fromFuel n threshold fuel source).1 =
      if reached.reason = .halt then
        RelocatedReadPlan.read n reached.state.heap fuel reached.state.registers.d
      else none := by
  simp only [fromFuel,decode_value,run_value]

private theorem fromFuel_work {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ n fuel source,
      (fromFuel n threshold fuel source).2 ≤ p.eval fuel+RelocatedReadPlan.readWork n fuel+1 := by
  obtain ⟨p,work⟩ := CheckedValidatedDispatch.runBits_polynomial table positive
  refine ⟨p,?_⟩
  intro n fuel source
  exact (decode_work n fuel (run threshold fuel source)).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (work fuel (PhysicalSourceDispatch.parseLabel 48) source) _) 1)

private def withAllowance (readPlan : (n threshold fuel : Nat) → Bits → Read (Plan n))
    (n threshold : Nat) (source : Bits) : Read (Plan n) :=
  let allowance := CheckedFuelNatural.make source
  let plan := readPlan n threshold allowance.1 source
  (plan.1,allowance.2+plan.2)

def fromSource (n threshold : Nat) (source : Bits) : Read (Plan n) :=
  withAllowance fromFuel n threshold source

attribute [local irreducible] CheckedFuelNatural.make CheckedLargerFuel.dispatch
  BinaryFractionalGuesses.solveInput in
theorem fromSource_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (fromSource n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  let source := PhysicalSourceDispatch.input D
  let fuel := (CheckedFuelNatural.make source).1
  have enough : PhysicalSourceDispatch.steps D+1 ≤ fuel := by
    unfold fuel
    rw [CheckedFuelNatural.make_value,Polynomial.eval_add,Polynomial.eval_one]
    exact Nat.add_le_add_right (PhysicalSourceDispatch.steps_polynomial D) 1
  change (fromFuel n threshold fuel source).1 = _
  calc
    _ = CheckedLargerFuel.compute threshold fuel D := by
      simpa only [CheckedLargerFuel.compute,CheckedLargerFuel.dispatch] using
        fromFuel_value n threshold fuel source
    _ = _ := CheckedLargerFuel.compute_value D positive enough

attribute [local irreducible] CheckedFuelNatural.make PhysicalSourceDispatch.input in
private theorem withAllowance_polynomial {threshold : Nat}
    (readPlan : (n threshold fuel : Nat) → Bits → Read (Plan n))
    (readCost : Nat → Nat → Nat)
    (costPolynomial : Polynomial Nat → Polynomial Nat → Polynomial Nat)
    (cost_eval : ∀ n fuel size, (costPolynomial n fuel).eval size = readCost (n.eval size) (fuel.eval size))
    (cost_mono : ∀ {n m} fuel, n ≤ m → readCost n fuel ≤ readCost m fuel)
    (work : ∃ p : Polynomial Nat, ∀ n fuel source,
      (readPlan n threshold fuel source).2 ≤ p.eval fuel+readCost n fuel+1) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (withAllowance readPlan n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  let cap := PhysicalSourceDispatch.instructionPolynomial+1
  obtain ⟨p,paid⟩ := work
  refine ⟨CheckedFuelNatural.budget+(p.comp cap+costPolynomial Polynomial.X cap+1),?_⟩
  intro n D
  let source := PhysicalSourceDispatch.input D
  let fuel := (CheckedFuelNatural.make source).1
  let width := source.length
  have sizes : n ≤ width := by
    simpa only [width,source,PhysicalSourceDispatch.input,SourcePacking.encode] using
      (SourcePacking.input_metrics D.costs D.adjacency D.demands).1
  have normalized : fuel = cap.eval width := CheckedFuelNatural.make_value source
  have decode : readCost n (cap.eval width) ≤
      readCost width (cap.eval width) :=
    cost_mono _ sizes
  have dispatch : (readPlan n threshold fuel source).2 ≤
      p.eval (cap.eval width)+readCost width (cap.eval width)+1 := by
    calc
      _ ≤ p.eval fuel+readCost n fuel+1 := paid n fuel source
      _ = p.eval (cap.eval width)+readCost n (cap.eval width)+1 := by rw [normalized]
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left decode _) 1
  change (CheckedFuelNatural.make source).2+(readPlan n threshold fuel source).2 ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_comp,cost_eval,Polynomial.eval_X]
  exact Nat.add_le_add (CheckedFuelNatural.make_work source) dispatch

theorem fromSource_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (fromSource n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length :=
  withAllowance_polynomial fromFuel RelocatedReadPlan.readWork RelocatedReadPlan.readWork
    RelocatedReadPlan.readWork_eval (fun _ fit => RelocatedReadPlan.readWork_mono fit le_rfl)
    (fromFuel_work positive)

private def copiedRun (threshold fuel : Nat) (source : Bits) : Run 13384 × Nat :=
  CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) source

private theorem copiedRun_value (threshold fuel : Nat) (source : Bits) :
    (copiedRun threshold fuel source).1 = (run threshold fuel source).1 := by
  rw [run_value]
  unfold copiedRun
  rw [CachedCopiedDispatch.run_eq,CopiedMemoryDispatch.run_value]
  rw [show table.get = PhysicalCanonicalChecked.program from PhysicalCanonicalChecked.checkedInstructions_value]

private theorem copiedRun_fits {threshold : Nat} (positive : 0 < threshold) (fuel : Nat) (source : Bits) :
    let reached := (copiedRun threshold fuel source).1.state
    RelocatedRecordRead.Fits reached.heap fuel ∧ reached.registers.d ≤ fuel := by
  simp only [copiedRun_value,run_value]
  let pc := PhysicalSourceDispatch.parseLabel 48
  let done := CheckedCompactDispatch.run PhysicalCanonicalChecked.program threshold fuel (initial pc source)
  have capacity := (CheckedCompactFootprint.initial_run_space PhysicalCanonicalChecked.program
    threshold fuel pc source).1
  have safe := CheckedDispatchWidths.drive_safe PhysicalCanonicalChecked.program positive fuel
    (Or.inl (CheckedEmptyHeapStart.initial_cold pc source)) [] 0
  change CheckedDispatchWidths.Safe done.state at safe
  obtain ⟨roots,_,fields⟩ := CheckedDispatchWidths.fitted safe capacity
  exact ⟨⟨capacity,fields⟩,Nat.le_of_lt_succ (roots .r3)⟩

private def decodeCopied (n fuel : Nat) (out : Run 13384 × Nat) : Read (Plan n) :=
  if out.1.reason = .halt then
    let finished := RelocatedReadPlan.readCached n out.1.state.heap fuel out.1.state.registers.d
    (finished.1,out.2+finished.2+1)
  else (none,out.2+1)

private theorem decodeCopied_value (n fuel : Nat) (out : Run 13384 × Nat) :
    (decodeCopied n fuel out).1 =
      if out.1.reason = .halt then
        RelocatedReadPlan.read n out.1.state.heap fuel out.1.state.registers.d
      else none := by
  unfold decodeCopied
  split
  · rw [RelocatedReadPlan.readCached_eq]
    exact RelocatedReadPlan.readCopied_value _ _ _ _
  · rfl

private theorem decodeCopied_work (n fuel : Nat) (out : Run 13384 × Nat)
    (fits : RelocatedRecordRead.Fits out.1.state.heap fuel) (address : out.1.state.registers.d ≤ fuel) :
    (decodeCopied n fuel out).2 ≤ out.2+RelocatedReadPlan.copiedReadWork n fuel fuel+1 := by
  unfold decodeCopied
  split
  · have cost := RelocatedReadPlan.readCopied_work n fits fuel address
    rw [← RelocatedReadPlan.readCached_eq] at cost
    exact Nat.add_le_add_right (Nat.add_le_add_left cost out.2) 1
  · exact Nat.add_le_add_right (Nat.le_add_right _ _) 1

private def fromCopiedFuel (n threshold fuel : Nat) (source : Bits) : Read (Plan n) :=
  decodeCopied n fuel (copiedRun threshold fuel source)

private theorem fromCopiedFuel_value (n threshold fuel : Nat) (source : Bits) :
    (fromCopiedFuel n threshold fuel source).1 = (fromFuel n threshold fuel source).1 := by
  simp only [fromCopiedFuel,fromFuel,decodeCopied_value,decode_value,copiedRun_value]

private theorem fromCopiedFuel_work {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ n fuel source,
      (fromCopiedFuel n threshold fuel source).2 ≤ p.eval fuel+RelocatedReadPlan.copiedReadWork n fuel fuel+1 := by
  obtain ⟨p,work⟩ := CopiedMemoryDispatch.run_polynomial table positive
  refine ⟨p,?_⟩
  intro n fuel source
  obtain ⟨fits,address⟩ := copiedRun_fits positive fuel source
  have cached : (copiedRun threshold fuel source).2 ≤ p.eval fuel := by
    unfold copiedRun
    rw [CachedCopiedDispatch.run_eq]
    exact work fuel (PhysicalSourceDispatch.parseLabel 48) source
  exact (decodeCopied_work n fuel (copiedRun threshold fuel source) fits address).trans
    (Nat.add_le_add_right (Nat.add_le_add_right cached _) 1)

def fromCopiedSource (n threshold : Nat) (source : Bits) : Read (Plan n) :=
  withAllowance fromCopiedFuel n threshold source

theorem fromCopiedSource_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (fromCopiedSource n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  have equal (source : Bits) : (fromCopiedSource n threshold source).1 = (fromSource n threshold source).1 := by
    simp only [fromCopiedSource,fromSource,withAllowance,fromCopiedFuel_value]
  exact (equal _).trans (fromSource_value D positive)

theorem fromCopiedSource_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (fromCopiedSource n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length :=
  withAllowance_polynomial fromCopiedFuel
    (fun n fuel => RelocatedReadPlan.copiedReadWork n fuel fuel)
    (fun n fuel => RelocatedReadPlan.copiedReadWork n fuel fuel)
    (fun n fuel => RelocatedReadPlan.copiedReadWork_eval n fuel fuel)
    (fun _ fit => RelocatedReadPlan.copiedReadWork_mono fit le_rfl le_rfl)
    (fromCopiedFuel_work positive)


private def decodeRom (n fuel : Nat) (output : Read (Run 13384)) : Read (Plan n) :=
  match output.1 with
  | none => (none, output.2)
  | some state => decodeCopied n fuel (state, output.2)

private theorem decodeRom_add_charge (n fuel extra : Nat) (output : Run 13384 × Nat) :
    let plan := decodeCopied n fuel output
    decodeRom n fuel (some output.1, extra + output.2) = (plan.1, extra + plan.2) := by
  obtain ⟨state, fee⟩ := output
  unfold decodeRom decodeCopied
  dsimp only
  split <;> simp only [Nat.add_assoc]

private def fromRomFuel (n threshold fuel : Nat) (source : Bits) : Read (Plan n) :=
  decodeRom n fuel (CanonicalInstructionRom.run threshold fuel source)

private theorem fromRomFuel_eq (n threshold fuel : Nat) (source : Bits) :
    let original := fromCopiedFuel n threshold fuel source
    fromRomFuel n threshold fuel source = (original.1, CanonicalInstructionRom.load.2 + original.2) :=
  (congrArg (decodeRom n fuel) (CanonicalInstructionRom.run_spec threshold fuel source)).trans
    (decodeRom_add_charge n fuel CanonicalInstructionRom.load.2 (copiedRun threshold fuel source))

private theorem withAllowance_add_charge (extra : Nat)
    (before after : (n threshold fuel : Nat) → Bits → Read (Plan n))
    (same : ∀ n threshold fuel source,
      let plan := before n threshold fuel source
      after n threshold fuel source = (plan.1, extra + plan.2))
    (n threshold : Nat) (source : Bits) :
    let original := withAllowance before n threshold source
    withAllowance after n threshold source = (original.1, extra + original.2) := by
  simp only [withAllowance, same]
  congr 1
  ac_rfl

/-- Use the serialized immutable program before the checked fractional
dispatch and the existing addressed terminal-plan reader. -/
def fromRomSource (n threshold : Nat) (source : Bits) : Read (Plan n) :=
  withAllowance fromRomFuel n threshold source

theorem fromRomSource_eq (n threshold : Nat) (source : Bits) :
    let original := fromCopiedSource n threshold source
    fromRomSource n threshold source = (original.1, CanonicalInstructionRom.load.2 + original.2) :=
  withAllowance_add_charge CanonicalInstructionRom.load.2 fromCopiedFuel fromRomFuel fromRomFuel_eq
    n threshold source

attribute [local irreducible] CheckedFuelNatural.make BinaryFractionalGuesses.solveInput in
theorem fromRomSource_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (fromRomSource n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  exact (congrArg Prod.fst (fromRomSource_eq n threshold (PhysicalSourceDispatch.input D))).trans
    (fromCopiedSource_value D positive)

theorem fromRomSource_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (fromRomSource n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨p, bound⟩ := fromCopiedSource_polynomial positive
  refine ⟨Polynomial.C (InstructionRom.readBudget 13384) + p, fun D => ?_⟩
  rw [fromRomSource_eq, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.add_le_add CanonicalInstructionRom.load_spec.2 (bound D)

private def fromWrittenRomFuel (n threshold fuel : Nat) (source : Bits) : Read (Plan n) :=
  decodeRom n fuel (MeasuredCanonicalRomWriter.run threshold fuel source)

private theorem fromWrittenRomFuel_eq (n threshold fuel : Nat) (source : Bits) :
    let prior := fromRomFuel n threshold fuel source
    fromWrittenRomFuel n threshold fuel source = (prior.1, MeasuredCanonicalRomWriter.encoded.2 + prior.2) := by
  unfold fromWrittenRomFuel fromRomFuel
  rw [MeasuredCanonicalRomWriter.run_eq]
  cases CanonicalInstructionRom.run threshold fuel source with
  | mk result fee =>
    cases result with
    | none => rfl
    | some state => exact decodeRom_add_charge n fuel MeasuredCanonicalRomWriter.encoded.2 (state, fee)

def fromWrittenRomSource (n threshold : Nat) (source : Bits) : Read (Plan n) :=
  withAllowance fromWrittenRomFuel n threshold source

theorem fromWrittenRomSource_eq (n threshold : Nat) (source : Bits) :
    let prior := fromRomSource n threshold source
    fromWrittenRomSource n threshold source = (prior.1, MeasuredCanonicalRomWriter.encoded.2 + prior.2) :=
  withAllowance_add_charge MeasuredCanonicalRomWriter.encoded.2 fromRomFuel fromWrittenRomFuel
    fromWrittenRomFuel_eq n threshold source

private theorem first_of_added_fee {A : Type} (original next : A × Nat) (fee : Nat)
    (same : next = (original.1, fee + original.2)) : next.1 = original.1 := by
  cases same
  rfl

attribute [local irreducible] fromRomSource fromWrittenRomSource MeasuredCanonicalRomWriter.encoded in
theorem fromWrittenRomSource_agrees (n threshold : Nat) (source : Bits) :
    (fromWrittenRomSource n threshold source).1 = (fromRomSource n threshold source).1 :=
  first_of_added_fee (fromRomSource n threshold source) (fromWrittenRomSource n threshold source)
    MeasuredCanonicalRomWriter.encoded.2 (fromWrittenRomSource_eq n threshold source)

attribute [local irreducible] CheckedFuelNatural.make BinaryFractionalGuesses.solveInput
  fromRomSource fromWrittenRomSource MeasuredCanonicalRomWriter.encoded in
theorem fromWrittenRomSource_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (fromWrittenRomSource n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  (fromWrittenRomSource_agrees n threshold (PhysicalSourceDispatch.input D)).trans
    (fromRomSource_value (threshold := threshold) D positive)

theorem fromWrittenRomSource_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (fromWrittenRomSource n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨p, bound⟩ := fromRomSource_polynomial positive
  refine ⟨Polynomial.C (MeasuredInstructionRomWriter.budget 13384) + p, fun D => ?_⟩
  rw [fromWrittenRomSource_eq, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.add_le_add (MeasuredInstructionRomWriter.write_paid _ _) (bound D)

private def fromStreamedRomFuel (n threshold fuel : Nat) (source : Bits) : Read (Plan n) :=
  decodeRom n fuel (StreamedCanonicalInstructionRom.run threshold fuel source)

private theorem fromStreamedRomFuel_eq (n threshold fuel : Nat) (source : Bits) :
    let prior := fromRomFuel n threshold fuel source
    fromStreamedRomFuel n threshold fuel source =
      (prior.1, StreamedCanonicalInstructionRom.source.2 + prior.2) := by
  unfold fromStreamedRomFuel fromRomFuel
  rw [StreamedCanonicalInstructionRom.run_eq]
  cases CanonicalInstructionRom.run threshold fuel source with
  | mk result fee =>
    cases result with
    | none => rfl
    | some state => exact decodeRom_add_charge n fuel StreamedCanonicalInstructionRom.source.2 (state, fee)

def fromStreamedRomSource (n threshold : Nat) (source : Bits) : Read (Plan n) :=
  withAllowance fromStreamedRomFuel n threshold source

theorem fromStreamedRomSource_eq (n threshold : Nat) (source : Bits) :
    let prior := fromRomSource n threshold source
    fromStreamedRomSource n threshold source = (prior.1, StreamedCanonicalInstructionRom.source.2 + prior.2) :=
  withAllowance_add_charge StreamedCanonicalInstructionRom.source.2 fromRomFuel fromStreamedRomFuel
    fromStreamedRomFuel_eq n threshold source

attribute [local irreducible] CheckedFuelNatural.make BinaryFractionalGuesses.solveInput
  fromRomSource fromStreamedRomSource StreamedCanonicalInstructionRom.source in
theorem fromStreamedRomSource_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (fromStreamedRomSource n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  let encoded := PhysicalSourceDispatch.input D
  have equal := first_of_added_fee (fromRomSource n threshold encoded)
    (fromStreamedRomSource n threshold encoded) StreamedCanonicalInstructionRom.source.2
    (fromStreamedRomSource_eq n threshold encoded)
  exact equal.trans (fromRomSource_value (threshold := threshold) D positive)

theorem fromStreamedRomSource_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (fromStreamedRomSource n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨p, bound⟩ := fromRomSource_polynomial positive
  refine ⟨Polynomial.C (MeasuredIndexedInstructionRom.budget 13384) + p, fun D => ?_⟩
  rw [fromStreamedRomSource_eq, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.add_le_add StreamedCanonicalInstructionRom.source_paid (bound D)

/-- A loader and checked dispatcher for a fixed canonical ROM. -/
abbrev RomDriver := Nat → Nat → Bits → Read (Run 13384)

def RomDriverSpec (driver : RomDriver) (fee : Nat) : Prop :=
  ∀ threshold fuel source,
    let prior := CanonicalInstructionRom.run threshold fuel source
    driver threshold fuel source = (prior.1, fee + prior.2)

private def fromVerifiedRomFuel (driver : RomDriver) (n threshold fuel : Nat) (source : Bits) :
    Read (Plan n) :=
  decodeRom n fuel (driver threshold fuel source)

private theorem fromVerifiedRomFuel_eq (driver : RomDriver) (fee : Nat) (agrees : RomDriverSpec driver fee)
    (n threshold fuel : Nat) (source : Bits) :
    let prior := fromRomFuel n threshold fuel source
    fromVerifiedRomFuel driver n threshold fuel source = (prior.1, fee + prior.2) := by
  unfold fromVerifiedRomFuel fromRomFuel
  rw [agrees threshold fuel source]
  cases CanonicalInstructionRom.run threshold fuel source with
  | mk result charge =>
    cases result with
    | none => rfl
    | some state => exact decodeRom_add_charge n fuel fee (state, charge)

def fromVerifiedRomSource (driver : RomDriver) (n threshold : Nat) (source : Bits) : Read (Plan n) :=
  withAllowance (fromVerifiedRomFuel driver) n threshold source

theorem fromVerifiedRomSource_eq (driver : RomDriver) (fee : Nat) (agrees : RomDriverSpec driver fee)
    (n threshold : Nat) (source : Bits) :
    let prior := fromRomSource n threshold source
    fromVerifiedRomSource driver n threshold source = (prior.1, fee + prior.2) :=
  withAllowance_add_charge fee fromRomFuel (fromVerifiedRomFuel driver)
    (fromVerifiedRomFuel_eq driver fee agrees) n threshold source

attribute [local irreducible] CheckedFuelNatural.make BinaryFractionalGuesses.solveInput
  fromRomSource fromVerifiedRomSource in
theorem fromVerifiedRomSource_value (driver : RomDriver) (fee : Nat) (agrees : RomDriverSpec driver fee)
    {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold) :
    (fromVerifiedRomSource driver n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  let source := PhysicalSourceDispatch.input D
  have equal := first_of_added_fee (fromRomSource n threshold source)
    (fromVerifiedRomSource driver n threshold source) fee
    (fromVerifiedRomSource_eq driver fee agrees n threshold source)
  exact equal.trans (fromRomSource_value (threshold := threshold) D positive)

theorem fromVerifiedRomSource_polynomial (driver : RomDriver) (fee : Nat) (agrees : RomDriverSpec driver fee)
    {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (fromVerifiedRomSource driver n threshold (PhysicalSourceDispatch.input D)).2 ≤
        p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨p, bound⟩ := fromRomSource_polynomial positive
  refine ⟨Polynomial.C fee + p, fun D => ?_⟩
  rw [fromVerifiedRomSource_eq driver fee agrees, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.add_le_add_left (bound D) fee

end DirectedFlowCutGap.CheckedCanonicalValidated
