import DirectedFlowCutGap.CheckedCompactFootprint
import DirectedFlowCutGap.CheckedEmptyHeapStart

/-! Reached array indices are bounded by the current heap extent. The cold
state permits the literal zero roots during the calls before allocation. -/
namespace DirectedFlowCutGap.CheckedDispatchWidths

open DispatchCore DispatchRelocation CheckedCompactionLayout CheckedEmptyHeapStart

def Safe {slots : Nat} (s : State slots) : Prop :=
  Cold s ∨ Renames id s s

private theorem selfOf {slots : Nat} {f : Nat → Nat} {s t : State slots} (related : Renames f s t) :
    Renames id s s :=
  identity s related.registerRange related.stackRange related.cellRange

private theorem finish_preserves {slots : Nat} (program : Fin slots → Instruction slots)
    {s t : State slots} {reason : Stop} (finished : step program s = .finished reason t) : t = s := by
  cases chosen : program s.pc with
  | halt =>
    simp only [step, chosen] at finished
    cases finished
    rfl
  | move | call => simp only [step, chosen, reduceCtorEq] at finished
  | make | request =>
    cases s
    simp only [step, chosen, allocate, reduceCtorEq] at finished
  | branch src a b c d =>
    cases found : s.heap[s.registers.get src]? with
    | none =>
      simp only [step, chosen, found] at finished
      cases finished
      rfl
    | some cell =>
      cases cell with
      | nil | pair => simp only [step, chosen, found, reduceCtorEq] at finished
      | flag bit => cases bit <;> simp only [step, chosen, found, reduceCtorEq] at finished
  | field dst src side next =>
    cases found : s.heap[s.registers.get src]? with
    | none =>
      simp only [step, chosen, found] at finished
      cases finished
      rfl
    | some cell =>
      cases cell with
      | pair => simp only [step,chosen,found,reduceCtorEq] at finished
      | nil | flag =>
        simp only [step, chosen, found] at finished
        cases finished
        rfl
  | ret src =>
    cases frames : s.stack with
    | nil =>
      simp only [step, chosen, frames] at finished
      cases finished
      rfl
    | cons frame rest => simp only [step,chosen,frames,reduceCtorEq] at finished
  | emit src next =>
    cases found : s.heap[s.registers.get src]? with
    | none =>
      simp only [step, chosen, found] at finished
      cases finished
      rfl
    | some cell =>
      cases cell with
      | flag => simp only [step,chosen,found,reduceCtorEq] at finished
      | nil | pair =>
        simp only [step, chosen, found] at finished
        cases finished
        rfl

private theorem prepare_safe {slots threshold : Nat} (positive : 0 < threshold)
    (elapsed : Nat) {s : State slots} (safe : Safe s) :
    Safe (prepare (CheckedCompactDispatch.propose threshold elapsed) s) := by
  rcases safe with cold | warm
  · have skip : CheckedCompactDispatch.propose threshold elapsed s = none := by
      unfold CheckedCompactDispatch.propose
      rw [cold.empty]
      exact ite_eq_left positive
    rw [prepare, skip]
    exact Or.inl cold
  · obtain ⟨_,moved⟩ := prepare_preserves (CheckedCompactDispatch.propose threshold elapsed) warm
    exact Or.inr (selfOf moved)

private theorem advance_safe {slots : Nat} (program : Fin slots → Instruction slots)
    {s t : State slots} (safe : Safe s) {event : Option Event}
    (finished : step program s = .advanced t event) : Safe t := by
  rcases safe with cold | warm
  · exact cold_advance program cold finished
  · have reached := step_matches program warm
    rw [finished] at reached
    obtain ⟨_,_,related⟩ := reached
    exact Or.inr (selfOf related)

theorem drive_safe {slots threshold : Nat} (program : Fin slots → Instruction slots)
    (positive : 0 < threshold) (fuel : Nat) {s : State slots} (safe : Safe s)
    (seen : List Event) (elapsed : Nat) :
    Safe (CheckedCompactionLayout.drive program (CheckedCompactDispatch.propose threshold) fuel s seen elapsed).state := by
  induction fuel generalizing s seen elapsed with
  | zero => exact safe
  | succ fuel ih =>
    let ready := prepare (CheckedCompactDispatch.propose threshold elapsed) s
    have checked : Safe ready := prepare_safe positive elapsed safe
    simp only [CheckedCompactionLayout.drive, ← show ready =
      prepare (CheckedCompactDispatch.propose threshold elapsed) s from rfl]
    cases outcome : step program ready with
    | finished reason last =>
      have same := finish_preserves program outcome
      exact same.symm ▸ checked
    | advanced next event =>
      have preserved := advance_safe program checked outcome
      cases event with
      | none => exact ih preserved seen (elapsed+1)
      | some row => exact ih preserved (row::seen) (elapsed+1)

def Fits {slots : Nat} (bound : Nat) (s : State slots) : Prop :=
  RegisterRange (bound+1) s.registers ∧
    (∀ frame ∈ s.stack, RegisterRange (bound+1) frame.saved) ∧
    ∀ {index : Nat} {cell : Cell}, s.heap[index]? = some cell → CellRange (bound+1) cell

theorem fitted {slots count : Nat} {s : State slots} (safe : Safe s) (heap : s.heap.size ≤ count) :
    Fits count s := by
  rcases safe with cold | warm
  · refine ⟨?_,?_,?_⟩
    · rw [cold.zeros]
      intro reg
      cases reg <;> exact Nat.zero_lt_succ _
    · intro frame member
      rw [cold.frames frame member]
      intro reg
      cases reg <;> exact Nat.zero_lt_succ _
    · intro index cell found
      simp only [cold.empty, Array.getElem?_empty, reduceCtorEq] at found
  · refine ⟨?_,?_,?_⟩
    · exact fun reg => Nat.lt_of_lt_of_le (warm.registerRange reg) (Nat.le_trans heap (Nat.le_succ _))
    · intro frame member reg
      exact Nat.lt_of_lt_of_le (warm.stackRange frame member reg) (Nat.le_trans heap (Nat.le_succ _))
    · intro index cell found
      have localFit := warm.cellRange found
      cases cell with
      | nil | flag => trivial
      | pair a b =>
        exact ⟨Nat.lt_of_lt_of_le localFit.1 (Nat.le_trans heap (Nat.le_succ _)),
          Nat.lt_of_lt_of_le localFit.2 (Nat.le_trans heap (Nat.le_succ _))⟩

theorem initial_addresses {slots threshold : Nat} (program : Fin slots → Instruction slots)
    (positive : 0 < threshold) (fuel : Nat) (pc : Fin slots) (source : List Bool) :
    let final := CheckedCompactDispatch.run program threshold fuel (initial pc source)
    Fits fuel final.state :=
  fitted (drive_safe program positive fuel (Or.inl (initial_cold pc source)) [] 0)
    (CheckedCompactFootprint.initial_run_space program threshold fuel pc source).1

end DirectedFlowCutGap.CheckedDispatchWidths
