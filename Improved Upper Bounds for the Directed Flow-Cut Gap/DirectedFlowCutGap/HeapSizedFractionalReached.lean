import DirectedFlowCutGap.HeapSizedPlanRead
import DirectedFlowCutGap.TerminalTypedDispatch
import DirectedFlowCutGap.CheckedCanonicalPlan

/-! Read the actual packed plan from a terminating dispatcher that keeps
only its terminal state. The executable list read uses the live heap
extent. The separate paid entry retains a dispatcher reservation. -/
namespace DirectedFlowCutGap.HeapSizedFractionalPlan

open BinaryArithmetic (Bits)
open DispatchCore (State Stop)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open Polynomial

private def decode (n : Nat) (terminal : State 13384 × Stop) : Read (Plan n) :=
  if terminal.2 = .halt then HeapSizedPlanRead.read n terminal.1.heap terminal.1.registers.d else (none,1)

/-- The executable entry uses the fixed checked instruction table. It
forms no numerical allowance, elapsed counter or diagnostic event list.
The returned fee covers terminal readback. -/
def reached {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold)
    (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) : Read (Plan n) :=
  decode n (TerminalTypedDispatch.withTable D positive source isInput PhysicalCanonicalChecked.checkedInstructions
    PhysicalCanonicalChecked.checkedInstructions_value)

private theorem decoded_standard {n threshold : Nat} (D : BinaryFractionalGuesses.Input n)
    (positive : 0 < threshold) :
    RelocatedReadPlan.read n (PhysicalCanonicalChecked.run threshold D).state.heap
      (PhysicalSourceDispatch.steps D+1) (PhysicalCanonicalChecked.run threshold D).state.registers.d =
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  have old := CheckedCanonicalPlan.compute_eq D positive
  change (if (PhysicalCanonicalChecked.run threshold D).reason = .halt then
    RelocatedReadPlan.read n (PhysicalCanonicalChecked.run threshold D).state.heap
      (PhysicalSourceDispatch.steps D+1) (PhysicalCanonicalChecked.run threshold D).state.registers.d
    else none) = _ at old
  have stopped := (PhysicalCanonicalChecked.complete D positive).1
  rwa [ite_eq_left stopped] at old

private theorem decode_halt (n : Nat) (terminal : DispatchCore.Run 13384) (stopped : terminal.reason = .halt) :
    decode n (terminal.state,terminal.reason) = HeapSizedPlanRead.read n terminal.state.heap terminal.state.registers.d := by
  unfold decode
  dsimp only
  exact ite_eq_left stopped

attribute [local irreducible] PhysicalCanonicalChecked.run PhysicalSourceDispatch.input in
theorem reached_readback {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold)
    (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    let terminal := PhysicalCanonicalChecked.run threshold D
    reached D positive source isInput = HeapSizedPlanRead.read n terminal.state.heap terminal.state.registers.d := by
  dsimp only
  unfold reached
  have state := TerminalTypedDispatch.withTable_value D positive source isInput
    PhysicalCanonicalChecked.checkedInstructions PhysicalCanonicalChecked.checkedInstructions_value
  exact (congrArg (decode n) state).trans (decode_halt n (PhysicalCanonicalChecked.run threshold D)
    (PhysicalCanonicalChecked.complete D positive).1)

theorem reached_value {n threshold : Nat} (D : BinaryFractionalGuesses.Input n) (positive : 0 < threshold)
    (source : Bits) (isInput : source = PhysicalSourceDispatch.input D) :
    (reached D positive source isInput).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  rw [reached_readback]
  exact HeapSizedPlanRead.read_value (decoded_standard D positive)


end DirectedFlowCutGap.HeapSizedFractionalPlan
