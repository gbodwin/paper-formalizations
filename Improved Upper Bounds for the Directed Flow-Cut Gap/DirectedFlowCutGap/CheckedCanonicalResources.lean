import DirectedFlowCutGap.CheckedCanonicalPlan
import DirectedFlowCutGap.CheckedDispatchWork
import DirectedFlowCutGap.SourcePackingInputLength

/-! Structural accounting for the canonical compact fractional phase, from
its literal instruction source to the fully decoded plan. -/
namespace DirectedFlowCutGap.CheckedCanonicalResources

open DispatchCore
open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open Polynomial

private def finish {slots : Nat} (n fuel : Nat) (run : Run slots × Nat) : Read (Plan n) :=
  if run.1.reason = .halt then
    let decoded := RelocatedReadPlan.readMeasured n run.1.state.heap fuel run.1.state.registers.d
    (decoded.1,run.2+decoded.2+1)
  else (none,run.2+1)

private theorem finish_value {slots : Nat} (n fuel : Nat) (run : Run slots × Nat) :
    (finish n fuel run).1 = (if run.1.reason = .halt then
      RelocatedReadPlan.read n run.1.state.heap fuel run.1.state.registers.d else none) := by
  unfold finish
  split
  · exact RelocatedReadPlan.readMeasured_value _ _ _ _
  · rfl

private theorem finish_work {slots : Nat} (n fuel : Nat) (run : Run slots × Nat) :
    (finish n fuel run).2 ≤ run.2+RelocatedReadPlan.readWork n fuel+1 := by
  unfold finish
  split
  · exact Nat.add_le_add_right (Nat.add_le_add_left (RelocatedReadPlan.readMeasured_work n
      run.1.state.heap fuel run.1.state.registers.d) run.2) 1
  · exact Nat.add_le_add_right (Nat.le_add_right _ _) 1

private def dispatch {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Run 13384 × Nat :=
  CheckedDispatchWork.driveMeasured PhysicalCanonicalChecked.program threshold (PhysicalSourceDispatch.steps D+1)
    (initial (PhysicalSourceDispatch.parseLabel 48) (PhysicalSourceDispatch.input D)) [] 0

def measured {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  finish n (PhysicalSourceDispatch.steps D+1) (dispatch threshold D)

private theorem dispatch_value {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) :
    (dispatch threshold D).1 = PhysicalCanonicalChecked.run threshold D :=
  (CheckedDispatchWork.initial_work PhysicalCanonicalChecked.program threshold (PhysicalSourceDispatch.steps D+1)
    (PhysicalSourceDispatch.parseLabel 48) (PhysicalSourceDispatch.input D)).1

attribute [local irreducible] dispatch PhysicalSourceDispatch.steps PhysicalCanonicalChecked.run

theorem measured_value {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) :
    (measured threshold D).1 = CheckedCanonicalPlan.compute threshold D := by
  rw [measured, finish_value, dispatch_value]
  rfl

def workBound {R : Type*} [Semiring R] (n fuel : R) : R :=
  fuel*(13*fuel+14)+RelocatedReadPlan.readWork n fuel+1

theorem measured_work {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) :
    (measured threshold D).2 ≤ workBound n (PhysicalSourceDispatch.steps D+1) := by
  let fuel := PhysicalSourceDispatch.steps D+1
  have paid : (dispatch threshold D).2 ≤ fuel*(13*fuel+14) := by
    unfold dispatch
    exact (CheckedDispatchWork.initial_work PhysicalCanonicalChecked.program threshold fuel
      (PhysicalSourceDispatch.parseLabel 48) (PhysicalSourceDispatch.input D)).2
  exact (finish_work n fuel (dispatch threshold D)).trans
    (Nat.add_le_add_right (Nat.add_le_add_right paid (RelocatedReadPlan.readWork n fuel)) 1)

theorem workBound_mono {n m fuel wide : Nat} (nodes : n ≤ m) (steps : fuel ≤ wide) :
    workBound n fuel ≤ workBound m wide := by
  unfold workBound
  have bigger := RelocatedReadPlan.readWork_mono nodes steps
  gcongr

theorem workBound_eval (n fuel : Polynomial Nat) (size : Nat) :
    (workBound n fuel).eval size = workBound (n.eval size) (fuel.eval size) := by
  simp [workBound, RelocatedReadPlan.readWork_eval]

theorem measured_polynomial (threshold : Nat) :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (measured threshold D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length := by
  let bound := PhysicalSourceDispatch.instructionPolynomial+1
  refine ⟨workBound Polynomial.X bound, ?_⟩
  intro n D
  let size := (PhysicalSourceDispatch.input D).length
  have nodes : n ≤ size := (SourcePacking.input_metrics D.costs D.adjacency D.demands).1
  have dispatch : PhysicalSourceDispatch.steps D+1 ≤ bound.eval size := by
    simpa only [bound, Polynomial.eval_add, Polynomial.eval_one] using
      Nat.add_le_add_right (PhysicalSourceDispatch.steps_polynomial D) 1
  change (measured threshold D).2 ≤ (workBound Polynomial.X bound).eval size
  rw [workBound_eval, Polynomial.eval_X]
  exact (measured_work threshold D).trans (workBound_mono nodes dispatch)

private def dispatchFromBits (threshold fuel : Nat) (source : Bits) : Run 13384 × Nat :=
  CheckedDispatchWork.driveMeasured PhysicalCanonicalChecked.program threshold fuel
    (initial (PhysicalSourceDispatch.parseLabel 48) source) [] 0

private theorem dispatchFromBits_value (threshold fuel : Nat) (source : Bits) :
    (dispatchFromBits threshold fuel source).1 =
      CheckedCompactDispatch.run PhysicalCanonicalChecked.program threshold fuel
        (initial (PhysicalSourceDispatch.parseLabel 48) source) :=
  (CheckedDispatchWork.initial_work PhysicalCanonicalChecked.program threshold fuel
    (PhysicalSourceDispatch.parseLabel 48) source).1

/-- Use a supplied instruction allowance and literal instruction source. -/
def measuredFromFuel (n threshold fuel : Nat) (source : Bits) : Read (Plan n) :=
  finish n fuel (dispatchFromBits threshold fuel source)

theorem measuredFromFuel_value (n threshold fuel : Nat) (source : Bits) :
    let run := CheckedCompactDispatch.run PhysicalCanonicalChecked.program threshold fuel
      (initial (PhysicalSourceDispatch.parseLabel 48) source)
    (measuredFromFuel n threshold fuel source).1 = (if run.reason = .halt then
      RelocatedReadPlan.read n run.state.heap fuel run.state.registers.d else none) := by
  rw [measuredFromFuel, finish_value, dispatchFromBits_value]

theorem measuredFromFuel_work (n threshold fuel : Nat) (source : Bits) :
    (measuredFromFuel n threshold fuel source).2 ≤ workBound n fuel := by
  have paid : (dispatchFromBits threshold fuel source).2 ≤ fuel*(13*fuel+14) :=
    (CheckedDispatchWork.initial_work PhysicalCanonicalChecked.program threshold fuel
      (PhysicalSourceDispatch.parseLabel 48) source).2
  exact (finish_work n fuel _).trans
    (Nat.add_le_add_right (Nat.add_le_add_right paid (RelocatedReadPlan.readWork n fuel)) 1)

end DirectedFlowCutGap.CheckedCanonicalResources
