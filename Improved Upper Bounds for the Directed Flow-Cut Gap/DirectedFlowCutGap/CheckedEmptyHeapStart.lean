import DirectedFlowCutGap.CheckedCompactDispatch

/-! The canonical dispatcher first enters a call. Before its first allocation,
the empty heap and zero registers are common to both executions. -/
namespace DirectedFlowCutGap.CheckedEmptyHeapStart

open DispatchCore DispatchRelocation

def zeroRegisters : Registers := ⟨0,0,0,0⟩

private theorem zero_get (key : Register) : zeroRegisters.get key = 0 := by
  cases key <;> rfl

private theorem zero_set (key : Register) : zeroRegisters.set key 0 = zeroRegisters := by
  cases key <;> rfl

structure Cold {slots : Nat} (s : State slots) : Prop where
  empty : s.heap = #[]
  zeros : s.registers = zeroRegisters
  frames : ∀ f ∈ s.stack, f.saved = zeroRegisters

theorem initial_cold {slots : Nat} (pc : Fin slots) (source : List Bool) :
    Cold (initial pc source) :=
  ⟨rfl,rfl,fun _ member => (List.not_mem_nil member).elim⟩

private theorem zero_range : RegisterRange 1 zeroRegisters :=
  fun reg => zero_get reg ▸ Nat.zero_lt_succ 0

private theorem single_valid {slots : Nat} {s : State slots} (cold : Cold s) {item : Cell}
    (bounded : CellRange 1 item) (next : Fin slots) :
    let fresh := {s with heap := #[item], registers := zeroRegisters, pc := next}
    Renames id fresh fresh := by
  apply identity
  · exact zero_range
  · intro frame member
    change RegisterRange 1 frame.saved
    rw [cold.frames frame member]
    exact zero_range
  · intro i result found
    change (#[item] : Array Cell)[i]? = some result at found
    obtain ⟨within,_⟩ := Array.getElem?_eq_some_iff.mp found
    change i < 1 at within
    have zero : i = 0 := by omega
    subst i
    change some item = some result at found
    have eq := Option.some.inj found
    subst result
    exact bounded

private theorem allocated_state {slots : Nat} {s : State slots} (cold : Cold s)
    (destination : Register) (item : Cell) (next : Fin slots) (event : Option Event) :
    allocate s destination item next event =
      .advanced {s with heap := #[item], registers := zeroRegisters, pc := next} event := by
  cases s with
  | mk heap registers stack pc source =>
    have empty : heap = #[] := cold.empty
    have zero : registers = zeroRegisters := cold.zeros
    simp only [allocate, empty, zero]
    change Step.advanced ⟨#[item],zeroRegisters.set destination 0,stack,next,source⟩ event =
      Step.advanced ⟨#[item],zeroRegisters,stack,next,source⟩ event
    rw [zero_set]

theorem cold_advance {slots : Nat} (program : Fin slots → Instruction slots)
    {s advanced : State slots} {event : Option Event} (cold : Cold s)
    (reached : step program s = .advanced advanced event) :
    Cold advanced ∨ Renames id advanced advanced := by
  cases word : program s.pc with
  | halt => simp only [step, word, reduceCtorEq] at reached
  | move dst src next =>
    simp only [step, word, cold.zeros, zero_get, zero_set] at reached
    cases reached
    exact Or.inl ⟨cold.empty,rfl,cold.frames⟩
  | make dst recipe next =>
    rw [step, word] at reached
    change allocate s dst (recipe.cell s.registers) next none = _ at reached
    rw [allocated_state cold] at reached
    cases reached
    apply Or.inr (single_valid cold ?_ next)
    rw [cold.zeros]
    cases recipe with
    | nil | flag => trivial
    | pair a b =>
      change zeroRegisters.get a < 1 ∧ zeroRegisters.get b < 1
      exact ⟨zero_range a,zero_range b⟩
  | branch src a b c d =>
    simp only [step, word, cold.empty, Array.getElem?_empty, reduceCtorEq] at reached
  | field dst src right next =>
    simp only [step, word, cold.empty, Array.getElem?_empty, reduceCtorEq] at reached
  | call target continuation dst =>
    simp only [step, word] at reached
    cases reached
    refine Or.inl ⟨cold.empty,cold.zeros,?_⟩
    intro top member
    rcases List.mem_cons.mp member with equal | earlier
    · subst top
      exact cold.zeros
    · exact cold.frames top earlier
  | ret src =>
    cases checked : s.stack with
    | nil => simp only [step, word, checked, reduceCtorEq] at reached
    | cons first rest =>
      have root : first.saved = zeroRegisters := cold.frames first (by rw [checked]; exact List.mem_cons_self)
      have read : s.registers.get src = 0 := by rw [cold.zeros, zero_get]
      simp only [step, word, checked, root, read, zero_set] at reached
      cases reached
      refine Or.inl ⟨cold.empty,rfl,?_⟩
      intro frame member
      exact cold.frames frame (by rw [checked]; exact List.mem_cons_of_mem _ member)
  | request dst next =>
    let consumed := {s with source := s.source.tail}
    have rest : Cold consumed := ⟨cold.empty,cold.zeros,cold.frames⟩
    rw [step, word] at reached
    change allocate consumed dst (.flag (s.source.headD false)) next
      (some (.request (s.source.headD false))) = _ at reached
    rw [allocated_state rest] at reached
    cases reached
    exact Or.inr (single_valid rest (item := .flag (s.source.headD false)) trivial next)
  | emit src next =>
    simp only [step, word, cold.empty, Array.getElem?_empty, reduceCtorEq] at reached

private def preceding (event : Option Event) (previous : List Event) : List Event :=
  match event with
  | some item => item :: previous
  | none => previous

theorem drive_matches {slots : Nat} (program : Fin slots → Instruction slots)
    {threshold : Nat} (positive : 0 < threshold) (fuel : Nat)
    {s : State slots} (cold : Cold s) (previous : List Event) (elapsed : Nat) :
    let a := CheckedCompactionLayout.drive program (CheckedCompactDispatch.propose threshold)
      fuel s previous elapsed
    let b := DispatchCore.drive program fuel s previous elapsed
    a.reason = b.reason ∧ a.ticks = b.ticks ∧ a.eventsReversed = b.eventsReversed ∧
      (a.state = b.state ∨ ∃ f, Renames f a.state b.state) := by
  induction fuel generalizing s previous elapsed with
  | zero => exact ⟨rfl,rfl,rfl,Or.inl rfl⟩
  | succ fuel ih =>
    have noCollect : CheckedCompactDispatch.propose threshold elapsed s = none := by
      unfold CheckedCompactDispatch.propose
      rw [cold.empty]
      exact ite_eq_left positive
    have before : CheckedCompactionLayout.prepare (CheckedCompactDispatch.propose threshold elapsed) s = s := by
      rw [CheckedCompactionLayout.prepare, noCollect]
    cases transition : step program s with
    | finished reason state =>
      simp only [CheckedCompactionLayout.drive, DispatchCore.drive, before, transition, and_self, true_or]
    | advanced state event =>
      simp only [CheckedCompactionLayout.drive, DispatchCore.drive, before, transition]
      rcases cold_advance program cold transition with stillCold | warm
      · exact ih stillCold _ _
      · have same := CheckedCompactionLayout.drive_matches program (CheckedCompactDispatch.propose threshold)
          fuel warm (preceding event previous) (elapsed+1)
        exact ⟨same.1,same.2.1,same.2.2.1,Or.inr same.2.2.2⟩

end DirectedFlowCutGap.CheckedEmptyHeapStart
