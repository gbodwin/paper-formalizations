import DirectedFlowCutGap.CheckedFuelRun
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

end DirectedFlowCutGap.CheckedSetupComposition
