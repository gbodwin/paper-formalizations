import DirectedFlowCutGap.CheckedCompactDispatch
import DirectedFlowCutGap.DispatchHeapBound

/-! The checked collector does not grow the heap or stack. Each instruction
can allocate at most one cell and can add at most one saved frame. -/
namespace DirectedFlowCutGap.CheckedCompactFootprint

open DispatchCore CheckedCompactionLayout

theorem prepare_does_not_grow {slots : Nat} (threshold elapsed : Nat) (old : State slots) :
    (prepare (CheckedCompactDispatch.propose threshold elapsed) old).heap.size ≤ old.heap.size := by
  cases reached : CheckedCompactDispatch.propose threshold elapsed old with
  | none => simp only [prepare, reached, Nat.le_refl]
  | some next =>
    have collected : CheckedCompactDispatch.collect old = some next := by
      unfold CheckedCompactDispatch.propose at reached
      split at reached
      · contradiction
      · exact reached
    have fits := (CheckedCompactDispatch.collect_slot_counts collected).1
    by_cases checked : next.check old = true
    · simpa only [prepare, reached, checked, ite_true, Payload.state] using fits
    · simp only [prepare, reached, ite_eq_right checked, Nat.le_refl]

theorem prepare_frames {slots : Nat} (propose : State slots → Option (Payload slots))
    (old : State slots) : (prepare propose old).stack.length = old.stack.length := by
  cases reached : propose old with
  | none => simp only [prepare, reached]
  | some next =>
    by_cases checked : next.check old = true
    · simp only [prepare, reached, checked, ite_true]
      have same := congrArg List.length (next.check_sound checked).stack
      simpa only [List.length_map] using same
    · simp only [prepare, reached, ite_eq_right checked]

private def stateOf {slots : Nat} : Step slots → State slots
  | .advanced s _ | .finished _ s => s

theorem step_stack {slots : Nat} (program : Fin slots → Instruction slots) (s : State slots) :
    (stateOf (step program s)).stack.length ≤ s.stack.length+1 := by
  simp only [step]
  cases program s.pc with
  | move | halt => exact Nat.le_succ _
  | call => exact Nat.le_refl _
  | make | request =>
    cases s
    exact Nat.le_succ _
  | branch src _ _ _ _ =>
    dsimp only
    cases s.heap[s.registers.get src]? <;> exact Nat.le_succ _
  | field _ src _ _ =>
    dsimp only
    cases s.heap[s.registers.get src]? with
    | none => exact Nat.le_succ _
    | some cell => cases cell <;> exact Nat.le_succ _
  | ret _ =>
    dsimp only
    cases saved : s.stack with
    | nil => simp only [stateOf, saved, List.length_nil, Nat.zero_le]
    | cons _ rest => exact Nat.le_add_right _ 2
  | emit src _ =>
    dsimp only
    cases s.heap[s.registers.get src]? with
    | none => exact Nat.le_succ _
    | some cell => cases cell <;> exact Nat.le_succ _

theorem run_space {slots : Nat} (program : Fin slots → Instruction slots)
    (threshold fuel : Nat) (initial : State slots) (seen : List Event) (elapsed : Nat) :
    let out := CheckedCompactionLayout.drive program (CheckedCompactDispatch.propose threshold) fuel initial seen elapsed
    out.state.heap.size ≤ initial.heap.size+fuel ∧
      out.state.stack.length ≤ initial.stack.length+fuel := by
  induction fuel generalizing initial seen elapsed with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ fuel ih =>
    let ready := prepare (CheckedCompactDispatch.propose threshold elapsed) initial
    have memory := prepare_does_not_grow threshold elapsed initial
    have frames := prepare_frames (CheckedCompactDispatch.propose threshold elapsed) initial
    change ready.heap.size ≤ initial.heap.size at memory
    change ready.stack.length = initial.stack.length at frames
    have cellBound := DispatchHeapBound.step_size program ready
    have stackBound := step_stack program ready
    cases outcome : step program ready with
    | finished reason last =>
      rw [outcome] at cellBound stackBound
      change last.heap.size ≤ ready.heap.size+1 at cellBound
      change last.stack.length ≤ ready.stack.length+1 at stackBound
      simp only [CheckedCompactionLayout.drive, ← show ready =
        (prepare (CheckedCompactDispatch.propose threshold elapsed) initial) from rfl, outcome]
      exact ⟨by omega,by omega⟩
    | advanced next event =>
      rw [outcome] at cellBound stackBound
      change next.heap.size ≤ ready.heap.size+1 at cellBound
      change next.stack.length ≤ ready.stack.length+1 at stackBound
      cases event with
      | none =>
        simp only [CheckedCompactionLayout.drive, ← show ready =
          (prepare (CheckedCompactDispatch.propose threshold elapsed) initial) from rfl, outcome]
        obtain ⟨heap,stack⟩ := ih next seen (elapsed+1)
        exact ⟨by omega,by omega⟩
      | some item =>
        simp only [CheckedCompactionLayout.drive, ← show ready =
          (prepare (CheckedCompactDispatch.propose threshold elapsed) initial) from rfl, outcome]
        obtain ⟨heap,stack⟩ := ih next (item::seen) (elapsed+1)
        exact ⟨by omega,by omega⟩

theorem initial_run_space {slots : Nat} (program : Fin slots → Instruction slots)
    (threshold fuel : Nat) (pc : Fin slots) (source : List Bool) :
    let out := CheckedCompactDispatch.run program threshold fuel (initial pc source)
    out.state.heap.size ≤ fuel ∧ out.state.stack.length ≤ fuel := by
  simpa only [CheckedCompactDispatch.run, initial, Array.size_empty, List.length_nil, Nat.zero_add]
    using run_space program threshold fuel (initial pc source) [] 0

end DirectedFlowCutGap.CheckedCompactFootprint
