import DirectedFlowCutGap.DispatchCore
import Lean.Elab.Tactic.Omega

/-! A reference transition adds at most one heap cell. This bounds the
traversal limit for terminal readback without retaining that reference heap. -/
namespace DirectedFlowCutGap.DispatchHeapBound

open DispatchCore

private def resultState {slots : Nat} : Step slots → State slots
  | .finished _ state | .advanced state _ => state

private theorem allocation_size {slots : Nat} (state : State slots) (destination : Register)
    (cell : Cell) (next : Fin slots) (event : Option Event) :
    (resultState (allocate state destination cell next event)).heap.size = state.heap.size + 1 := by
  cases state
  simp only [allocate, resultState, Array.size_push]

theorem step_size {slots : Nat} (program : Fin slots → Instruction slots) (state : State slots) :
    (resultState (step program state)).heap.size ≤ state.heap.size + 1 := by
  simp only [step]
  cases program state.pc with
  | make | request =>
    rw [allocation_size]
    exact Nat.le_refl _
  | halt | move | call => exact Nat.le_succ _
  | branch src _ _ _ _ =>
    dsimp only
    cases state.heap[state.registers.get src]? <;> exact Nat.le_succ _
  | field dst src right next =>
    dsimp only
    cases state.heap[state.registers.get src]? with
    | none => exact Nat.le_succ _
    | some cell => cases cell <;> exact Nat.le_succ _
  | ret _ => cases state.stack <;> exact Nat.le_succ _
  | emit src _ =>
    dsimp only
    cases state.heap[state.registers.get src]? with
    | none => exact Nat.le_succ _
    | some cell => cases cell <;> exact Nat.le_succ _

private def during (event : Option Event) (previous : List Event) : List Event :=
  match event with
  | some e => e :: previous
  | none => previous

theorem drive_size {slots : Nat} (program : Fin slots → Instruction slots) (fuel : Nat)
    (state : State slots) (previous : List Event) (elapsed : Nat) :
    (drive program fuel state previous elapsed).state.heap.size ≤ state.heap.size + fuel := by
  induction fuel generalizing state previous elapsed with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    have allocated := step_size program state
    cases result : step program state with
    | finished _ out =>
      simp only [result, resultState] at allocated
      simp only [drive, result]
      omega
    | advanced out event =>
      simp only [result, resultState] at allocated
      have tail := ih out (during event previous) (elapsed+1)
      change (drive program (fuel+1) state previous elapsed).state.heap.size ≤ state.heap.size+(fuel+1)
      simp only [drive, result]
      change (drive program fuel out (during event previous) (elapsed+1)).state.heap.size ≤
        state.heap.size+(fuel+1)
      omega

end DirectedFlowCutGap.DispatchHeapBound
