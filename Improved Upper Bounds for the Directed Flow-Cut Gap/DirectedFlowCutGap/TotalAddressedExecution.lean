import DirectedFlowCutGap.AddressedCachedController

/-! A terminating addressed execution needs no computed fuel at runtime.
The termination witness is erased. The running interpreter executes the
same instructions and reports the same output and charge as the bounded one. -/
namespace DirectedFlowCutGap.TotalAddressedExecution

open ImmutableReferenceSimulation
open AddressedCachedController (Machine Execution Step tick)

def Next {C : ℕ} (p : Program C) (next current : Machine C) : Prop :=
  ∃ step, tick p current = some step ∧ step.advanced = true ∧ step.state = next

abbrev Ready {C : ℕ} (p : Program C) := {m : Machine C // Acc (Next p) m}

private theorem lift_access {C : ℕ} (p : Program C) {m : Machine C} (h : Acc (Next p) m) :
    ∀ proof : Acc (Next p) m, Acc (fun u v : Ready p => Next p u.1 v.1) ⟨m,proof⟩ := by
  induction h with
  | intro m _ ih =>
    intro ready
    exact .intro _ (fun u step => ih u.1 step u.2)

instance {C : ℕ} (p : Program C) : WellFoundedRelation (Ready p) :=
  ⟨fun u v => Next p u.1 v.1,⟨fun v => lift_access p v.2 v.2⟩⟩

def execute {C : ℕ} (p : Program C) (ready : Ready p) : Option (Execution C) :=
  match inspected : tick p ready.1 with
  | none => none
  | some step =>
    if advanced : step.advanced = true then
      let progress : Next p step.state ready.1 := ⟨step,inspected,advanced,rfl⟩
      (execute p ⟨step.state,ready.2.inv progress⟩).map fun tail =>
        ⟨tail.state,step.events++tail.events,step.operations+tail.operations+4*step.events.length+8⟩
    else some ⟨step.state,[],step.operations+8⟩
termination_by ready
decreasing_by exact progress

theorem ready_of_execute {C : ℕ} {p : Program C} {m : Machine C} {fuel : ℕ} {out : Execution C}
    (ran : AddressedCachedController.execute p fuel m = some out) : Acc (Next p) m := by
  induction fuel generalizing m out with
  | zero =>
    refine .intro _ ?_
    intro next reached
    obtain ⟨step,inspected,advanced,_⟩ := reached
    simp only [AddressedCachedController.execute,inspected,Option.bind_some,advanced,ite_true,reduceCtorEq] at ran
  | succ fuel ih =>
    refine .intro _ ?_
    intro next reached
    obtain ⟨step,inspected,advanced,rfl⟩ := reached
    simp only [AddressedCachedController.execute,inspected,Option.bind_some,advanced,ite_true] at ran
    obtain ⟨nextOut,rest,_⟩ := Option.map_eq_some_iff.mp ran
    exact ih rest

theorem matches_execute {C : ℕ} {p : Program C} {fuel : ℕ} (ready : Ready p) {out : Execution C}
    (ran : AddressedCachedController.execute p fuel ready.1 = some out) :
    execute p ready = some out := by
  induction fuel generalizing ready out with
  | zero =>
    rw [execute]
    split
    · rename_i missing
      simp only [AddressedCachedController.execute,missing,Option.bind_none,reduceCtorEq] at ran
    · rename_i step inspected
      by_cases advance : step.advanced = true
      · simp only [AddressedCachedController.execute,inspected,Option.bind_some,advance,ite_true,reduceCtorEq] at ran
      · rw [dite_eq_right advance]
        simpa only [AddressedCachedController.execute,inspected,Option.bind_some,ite_eq_right advance] using ran
  | succ fuel ih =>
    rw [execute]
    split
    · rename_i missing
      simp only [AddressedCachedController.execute,missing,Option.bind_none,reduceCtorEq] at ran
    · rename_i step inspected
      by_cases advance : step.advanced = true
      · rw [dite_eq_left advance]
        simp only [AddressedCachedController.execute,inspected,Option.bind_some,advance,ite_true] at ran
        obtain ⟨nextOut,rest,pair⟩ := Option.map_eq_some_iff.mp ran
        rw [ih _ rest]
        exact congrArg some pair
      · rw [dite_eq_right advance]
        simpa only [AddressedCachedController.execute,inspected,Option.bind_some,ite_eq_right advance] using ran

end DirectedFlowCutGap.TotalAddressedExecution
