import DirectedFlowCutGap.PhysicalCanonicalChecked
import DirectedFlowCutGap.RelocatedReadPlan
import DirectedFlowCutGap.DispatchHeapBound

/-! Run the canonical fractional dispatcher with checked heap compaction
and decode every field of its rounding plan from the compact terminal heap. -/
namespace DirectedFlowCutGap.CheckedCanonicalPlan

open DispatchCore DispatchRelocation
open PhysicalCanonicalChecked (run reference)

private def readTerminal {slots : Nat} (n limit : Nat) (completed : Run slots) :
    Option (PhysicalCoverReader.Plan n) :=
  if completed.reason = .halt then
    RelocatedReadPlan.read n completed.state.heap limit completed.state.registers.d
  else none

def compute {n : Nat} (threshold : Nat) (D : BinaryFractionalGuesses.Input n) :
    Option (PhysicalCoverReader.Plan n) :=
  readTerminal n (PhysicalSourceDispatch.steps D + 1) (run threshold D)

private theorem read_from_terminal {slots n limit : Nat} {compact original : Run slots}
    {out : BinaryFractionalGuesses.Output n} (stopped : compact.reason = .halt)
    (states : compact.state = original.state ∨ ∃ f, Renames f compact.state original.state)
    (heapBound : original.state.heap.size ≤ limit)
    (output : FinalDispatch.Output (NaturalDispatchRefinement.observation original.state).heap
      (NaturalDispatchRefinement.observation original.state).registers.d out) :
    readTerminal n limit compact = some (PhysicalCoverReader.plan out) := by
  have readOriginal : RelocatedReadPlan.read n original.state.heap original.state.heap.size
      original.state.registers.d = some (PhysicalCoverReader.plan out) :=
    (RelocatedReadPlan.reference_read original.state n original.state.registers.d).trans
      (PhysicalCoverReader.readPlan_eq output)
  have wider := RelocatedReadPlan.read_mono heapBound readOriginal
  rw [readTerminal, ite_eq_left stopped]
  rcases states with equal | ⟨address,renamed⟩
  · rw [equal]
    exact wider
  · have location : address compact.state.registers.d = original.state.registers.d :=
      congrArg Registers.d renamed.registers
    have bounded : compact.state.registers.d < compact.state.heap.size := renamed.registerRange .r3
    have mapped := RelocatedReadPlan.read_matches renamed n limit bounded
    rw [location] at mapped
    exact mapped.trans wider

private theorem from_empty {slots : Nat} (program : Fin slots → Instruction slots)
    (pc : Fin slots) (source : List Bool) (limit : Nat) :
    (DispatchCore.drive program limit (initial pc source) [] 0).state.heap.size ≤ limit := by
  have start : (initial pc source).heap.size = 0 := rfl
  have bound := DispatchHeapBound.drive_size program limit (initial pc source) [] 0
  rw [start, Nat.zero_add] at bound
  exact bound

theorem compute_eq {n : Nat} (D : BinaryFractionalGuesses.Input n)
    {threshold : Nat} (positive : 0 < threshold) :
    compute threshold D = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  obtain ⟨stopped,_,_,_,states,output⟩ := PhysicalCanonicalChecked.complete D positive
  exact read_from_terminal stopped states
    (from_empty PhysicalCanonicalChecked.program (PhysicalSourceDispatch.parseLabel 48)
      (PhysicalSourceDispatch.input D) (PhysicalSourceDispatch.steps D + 1)) output

end DirectedFlowCutGap.CheckedCanonicalPlan
