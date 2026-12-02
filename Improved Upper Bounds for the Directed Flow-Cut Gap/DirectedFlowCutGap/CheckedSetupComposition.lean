import DirectedFlowCutGap.CheckedFuelRun
import DirectedFlowCutGap.CheckedCanonicalValidated
import DirectedFlowCutGap.BinarySourceSerialization

/-! Compose the charged binary serializer and the dispatcher with its
computed allowance. The intermediate instruction string is the input to
both the allowance construction and the reached instructions. -/
namespace DirectedFlowCutGap.CheckedSetupComposition

open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open Polynomial

private structure Serializer where
  produce : ∀ {n : Nat}, BinaryFractionalGuesses.Input n → Bits × Nat
  bits : ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    (produce D).1 = PhysicalSourceDispatch.input D
  paid : ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
    (produce D).2 ≤ BinarySourceSerialization.budget (PhysicalSourceDispatch.input D).length

private structure Core where
  run (n threshold : Nat) : Bits → Read (Plan n)
  value : ∀ {n threshold : Nat} (D : BinaryFractionalGuesses.Input n), 0 < threshold →
    (run n threshold (PhysicalSourceDispatch.input D)).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1)
  paid : ∀ threshold : Nat, ∃ p : Polynomial Nat,
    ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (run n threshold (PhysicalSourceDispatch.input D)).2 ≤ p.eval (PhysicalSourceDispatch.input D).length

private opaque serializer : Serializer :=
  ⟨BinarySourceSerialization.run, BinarySourceSerialization.run_value, BinarySourceSerialization.run_paid⟩

private opaque core : Core :=
  ⟨CheckedFuelRun.measured, fun D positive => CheckedFuelRun.measured_value D positive,
    CheckedFuelRun.measured_polynomial⟩

private def compose {n : Nat} (framer : Serializer) (driver : Core)
    (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  let frame := framer.produce D
  let result := driver.run n threshold frame.1
  (result.1,frame.2+result.2)

private theorem compose_value {n threshold : Nat} (framer : Serializer) (driver : Core)
    (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold) :
    (compose framer driver threshold D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  change (driver.run n threshold (framer.produce D).1).1 = _
  rw [framer.bits]
  exact driver.value D positive

private theorem compose_work (framer : Serializer) (driver : Core) (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (compose framer driver threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length := by
  obtain ⟨p,bounded⟩ := driver.paid threshold
  refine ⟨BinarySourceSerialization.budget Polynomial.X+p,?_⟩
  intro n D
  rw [Polynomial.eval_add, BinarySourceSerialization.budget_eval, Polynomial.eval_X]
  have ran : (driver.run n threshold (framer.produce D).1).2 ≤ p.eval (PhysicalSourceDispatch.input D).length := by
    rw [framer.bits]
    exact bounded D
  exact Nat.add_le_add (framer.paid D) ran

def measured {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  compose serializer core threshold D

theorem measured_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold) :
    (measured threshold D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  compose_value serializer core D positive

theorem measured_polynomial (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (measured threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length :=
  compose_work serializer core threshold


private def usePositiveCore (candidate : (n threshold : Nat) → Bits → Read (Plan n))
    (returns : ∀ {n threshold : Nat} (D : BinaryFractionalGuesses.Input n), 0 < threshold →
      (candidate n threshold (PhysicalSourceDispatch.input D)).1 =
        some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1))
    (charged : ∀ {threshold : Nat}, 0 < threshold →
      ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
        (candidate n threshold (PhysicalSourceDispatch.input D)).2 ≤ p.eval (PhysicalSourceDispatch.input D).length) :
    Core where
  run n threshold source :=
    if 0 < threshold then candidate n threshold source else CheckedFuelRun.measured n threshold source
  value D positive := by
    rw [ite_eq_left positive]
    exact returns D positive
  paid threshold := by
    by_cases positive : 0 < threshold
    · obtain ⟨p,paid⟩ := charged positive
      exact ⟨p,fun D => by simpa only [ite_eq_left positive] using paid D⟩
    · obtain ⟨p,paid⟩ := CheckedFuelRun.measured_polynomial threshold
      exact ⟨p,fun D => by simpa only [ite_eq_right positive] using paid D⟩

private opaque validatedCore : Core :=
  usePositiveCore CheckedCanonicalValidated.fromSource
    (fun D positive => CheckedCanonicalValidated.fromSource_value D positive)
    (fun positive => CheckedCanonicalValidated.fromSource_polynomial positive)

private opaque copiedCore : Core :=
  usePositiveCore CheckedCanonicalValidated.fromCopiedSource
    (fun D positive => CheckedCanonicalValidated.fromCopiedSource_value D positive)
    (fun positive => CheckedCanonicalValidated.fromCopiedSource_polynomial positive)

def validated {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  compose serializer validatedCore threshold D

theorem validated_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold) :
    (validated threshold D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  compose_value serializer validatedCore D positive

theorem validated_polynomial (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (validated threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length :=
  compose_work serializer validatedCore threshold

def copied {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  compose serializer copiedCore threshold D

theorem copied_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold) :
    (copied threshold D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  compose_value serializer copiedCore D positive

theorem copied_polynomial (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (copied threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length :=
  compose_work serializer copiedCore threshold


private opaque romCore : Core :=
  usePositiveCore CheckedCanonicalValidated.fromRomSource
    (fun D positive => CheckedCanonicalValidated.fromRomSource_value D positive)
    (fun positive => CheckedCanonicalValidated.fromRomSource_polynomial positive)

def withInstructionRom {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  compose serializer romCore threshold D

theorem withInstructionRom_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (withInstructionRom threshold D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  compose_value serializer romCore D positive

theorem withInstructionRom_polynomial (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (withInstructionRom threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length :=
  compose_work serializer romCore threshold

private opaque writtenRomCore : Core :=
  usePositiveCore CheckedCanonicalValidated.fromWrittenRomSource
    (fun D positive => CheckedCanonicalValidated.fromWrittenRomSource_value D positive)
    (fun positive => CheckedCanonicalValidated.fromWrittenRomSource_polynomial positive)

def withWrittenInstructionRom {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  compose serializer writtenRomCore threshold D

theorem withWrittenInstructionRom_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (withWrittenInstructionRom threshold D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  compose_value serializer writtenRomCore D positive

theorem withWrittenInstructionRom_polynomial (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (withWrittenInstructionRom threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length :=
  compose_work serializer writtenRomCore threshold

private opaque streamedRomCore : Core :=
  usePositiveCore CheckedCanonicalValidated.fromStreamedRomSource
    (fun D positive => CheckedCanonicalValidated.fromStreamedRomSource_value D positive)
    (fun positive => CheckedCanonicalValidated.fromStreamedRomSource_polynomial positive)

def withStreamedInstructionRom {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  compose serializer streamedRomCore threshold D

theorem withStreamedInstructionRom_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    (withStreamedInstructionRom threshold D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  compose_value serializer streamedRomCore D positive

theorem withStreamedInstructionRom_polynomial (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (withStreamedInstructionRom threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length :=
  compose_work serializer streamedRomCore threshold

private def verifiedRomCore (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) : Core :=
  usePositiveCore (CheckedCanonicalValidated.fromVerifiedRomSource driver)
    (fun D positive => CheckedCanonicalValidated.fromVerifiedRomSource_value driver fee agrees D positive)
    (fun positive => CheckedCanonicalValidated.fromVerifiedRomSource_polynomial driver fee agrees positive)

def withVerifiedRom {n : Nat} (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee)
    (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  compose serializer (verifiedRomCore driver fee agrees) threshold D

theorem withVerifiedRom_value (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee)
    {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold) :
    (withVerifiedRom driver fee agrees threshold D).1 =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) :=
  compose_value serializer (verifiedRomCore driver fee agrees) D positive

theorem withVerifiedRom_polynomial (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (withVerifiedRom driver fee agrees threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length :=
  compose_work serializer (verifiedRomCore driver fee agrees) threshold

end DirectedFlowCutGap.CheckedSetupComposition
