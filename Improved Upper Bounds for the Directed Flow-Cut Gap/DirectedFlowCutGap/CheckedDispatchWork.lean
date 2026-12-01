import DirectedFlowCutGap.CheckedCompactFootprint

/-! Count the collector, validator and dispatched instruction at every
reached instruction boundary. The paired result retains the exact run. -/
namespace DirectedFlowCutGap.CheckedDispatchWork

open DispatchCore CheckedCompactionLayout
open CheckedCompactDispatch (collect collect_slot_counts measuredCollect measuredCollect_value measuredCollect_work propose)
open CheckedCompactFootprint (prepare_does_not_grow prepare_frames step_stack)

def prepareMeasured {slots : Nat} (threshold : Nat) (s : State slots) : State slots × Nat :=
  if s.heap.size < threshold then (s,1) else
    let candidate := measuredCollect s
    match candidate.1 with
    | none => (s,candidate.2+1)
    | some payload =>
      let screen := payload.measuredCheck s
      (if screen.1 then payload.state s else s,candidate.2+screen.2+1)

theorem prepareMeasured_value {slots : Nat} (threshold elapsed : Nat) (s : State slots) :
    (prepareMeasured threshold s).1 = prepare (propose threshold elapsed) s := by
  by_cases below : s.heap.size < threshold
  · simp only [prepareMeasured, prepare, propose, ite_eq_left below]
  · simp only [prepareMeasured, prepare, propose, ite_eq_right below, measuredCollect_value]
    cases found : collect s with
    | none => rfl
    | some payload => simp only [Payload.measuredCheck_value]

theorem prepareMeasured_work {slots : Nat} (threshold : Nat) (s : State slots) :
    (prepareMeasured threshold s).2 ≤ 6*s.heap.size+7*s.stack.length+13 := by
  have collected := measuredCollect_work s
  unfold prepareMeasured
  split
  · omega
  · simp only [measuredCollect_value]
    cases found : collect s with
    | none =>
      change (measuredCollect s).2+1 ≤ 6*s.heap.size+7*s.stack.length+13
      omega
    | some payload =>
      obtain ⟨heap,_,frames⟩ := collect_slot_counts found
      have checked := payload.measuredCheck_work s
      change (measuredCollect s).2+(payload.measuredCheck s).2+1 ≤ 6*s.heap.size+7*s.stack.length+13
      omega

private def extendEvents (event : Option Event) (seen : List Event) : List Event :=
  match event with
  | none => seen
  | some item => item::seen

def driveMeasured {slots : Nat} (program : Fin slots → Instruction slots) (threshold : Nat) :
    Nat → State slots → List Event → Nat → Run slots × Nat
  | 0,s,seen,elapsed => (⟨s,.fuel,seen,elapsed⟩,0)
  | fuel+1,s,seen,elapsed =>
    let ready := prepareMeasured threshold s
    match step program ready.1 with
    | .finished reason final => (⟨final,reason,seen,elapsed⟩,ready.2+1)
    | .advanced next event =>
      let tail := driveMeasured program threshold fuel next (extendEvents event seen) (elapsed+1)
      (tail.1,tail.2+ready.2+1)

theorem driveMeasured_value {slots : Nat} (program : Fin slots → Instruction slots) (threshold fuel : Nat)
    (s : State slots) (seen : List Event) (elapsed : Nat) :
    (driveMeasured program threshold fuel s seen elapsed).1 =
      CheckedCompactionLayout.drive program (propose threshold) fuel s seen elapsed := by
  induction fuel generalizing s seen elapsed with
  | zero => rfl
  | succ fuel ih =>
    simp only [driveMeasured, CheckedCompactionLayout.drive, prepareMeasured_value threshold elapsed]
    cases step program (prepare (propose threshold elapsed) s) with
    | finished reason last => rfl
    | advanced next event =>
      cases event with
      | none => exact ih next seen (elapsed+1)
      | some item => exact ih next (item::seen) (elapsed+1)

theorem driveMeasured_work {slots : Nat} (program : Fin slots → Instruction slots) (threshold fuel : Nat)
    (s : State slots) (seen : List Event) (elapsed : Nat) {heap stack : Nat}
    (heap_bound : s.heap.size+fuel ≤ heap) (stack_bound : s.stack.length+fuel ≤ stack) :
    (driveMeasured program threshold fuel s seen elapsed).2 ≤ fuel*(6*heap+7*stack+14) := by
  induction fuel generalizing s seen elapsed with
  | zero => simp only [driveMeasured, Nat.zero_mul, Nat.le_refl]
  | succ fuel ih =>
    let ready := prepare (propose threshold elapsed) s
    let budget := 6*heap+7*stack+14
    have one : (prepareMeasured threshold s).2+1 ≤ budget := by
      have paid := prepareMeasured_work threshold s
      dsimp only [budget]
      omega
    have space := prepare_does_not_grow threshold elapsed s
    have frames := prepare_frames (propose threshold elapsed) s
    have fresh := DispatchHeapBound.step_size program ready
    have pushed := step_stack program ready
    change ready.heap.size ≤ s.heap.size at space
    change ready.stack.length = s.stack.length at frames
    simp only [driveMeasured, prepareMeasured_value threshold elapsed, ← show
      ready = prepare (propose threshold elapsed) s from rfl]
    cases actual : step program ready with
    | finished reason last =>
      change (prepareMeasured threshold s).2+1 ≤ (fuel+1)*budget
      rw [Nat.succ_mul]
      exact Nat.le_trans one (Nat.le_add_left _ _)
    | advanced next event =>
      rw [actual] at fresh pushed
      change next.heap.size ≤ ready.heap.size+1 at fresh
      change next.stack.length ≤ ready.stack.length+1 at pushed
      have nextHeap : next.heap.size+fuel ≤ heap := by omega
      have nextStack : next.stack.length+fuel ≤ stack := by omega
      have tail := ih next (extendEvents event seen) (elapsed+1) nextHeap nextStack
      change _ ≤ fuel*budget at tail
      change (driveMeasured program threshold fuel next (extendEvents event seen) (elapsed+1)).2 +
        (prepareMeasured threshold s).2+1 ≤ (fuel+1)*budget
      rw [Nat.succ_mul]
      omega

/-- Structural work from the real empty-heap entry, including proposal
failure and failed validation. Each charged operation still has its own
representation-dependent bit cost. -/
theorem initial_work {slots : Nat} (program : Fin slots → Instruction slots) (threshold fuel : Nat)
    (pc : Fin slots) (source : List Bool) :
    let measured := driveMeasured program threshold fuel (initial pc source) [] 0
    measured.1 = CheckedCompactDispatch.run program threshold fuel (initial pc source) ∧
      measured.2 ≤ fuel*(13*fuel+14) := by
  have bounded := driveMeasured_work program threshold fuel (initial pc source) [] 0
      (heap := fuel) (stack := fuel)
      (by simp only [initial, Array.size_empty, Nat.zero_add, Nat.le_refl])
      (by simp only [initial, List.length_nil, Nat.zero_add, Nat.le_refl])
  have coefficients : 6*fuel+7*fuel+14 = 13*fuel+14 := by omega
  exact ⟨driveMeasured_value program threshold fuel (initial pc source) [] 0,
    coefficients ▸ bounded⟩

/-! The compiled measured driver carries its accumulated charge in a tail
call. The proof retains the exact returned run and the complete charge. -/

private def driveAcc {slots : Nat} (program : Fin slots → Instruction slots) (threshold : Nat) :
    Nat → State slots → List Event → Nat → Nat → Run slots × Nat
  | 0,state,seen,elapsed,paid => (⟨state,.fuel,seen,elapsed⟩,paid)
  | fuel+1,state,seen,elapsed,paid =>
    let ready := prepareMeasured threshold state
    let cost := paid+ready.2+1
    match step program ready.1 with
    | .finished reason final => (⟨final,reason,seen,elapsed⟩,cost)
    | .advanced next event =>
      driveAcc program threshold fuel next (extendEvents event seen) (elapsed+1) cost

private theorem driveAcc_eq {slots : Nat} (program : Fin slots → Instruction slots) (threshold fuel : Nat)
    (state : State slots) (seen : List Event) (elapsed paid : Nat) :
    driveAcc program threshold fuel state seen elapsed paid =
      let result := driveMeasured program threshold fuel state seen elapsed
      (result.1,result.2+paid) := by
  induction fuel generalizing state seen elapsed paid with
  | zero => simp only [driveAcc,driveMeasured,Nat.zero_add]
  | succ fuel ih =>
    cases actual : step program (prepareMeasured threshold state).1 with
    | finished reason final =>
      simp only [driveAcc,driveMeasured,actual,Prod.mk.injEq,true_and]
      omega
    | advanced next event =>
      simp only [driveAcc,driveMeasured,actual,ih,Prod.mk.injEq,true_and]
      omega

def driveTail {slots : Nat} (program : Fin slots → Instruction slots) (threshold fuel : Nat)
    (state : State slots) (seen : List Event) (elapsed : Nat) : Run slots × Nat :=
  driveAcc program threshold fuel state seen elapsed 0

@[csimp] theorem driveMeasured_compiler_eq : @driveMeasured = @driveTail := by
  funext slots program threshold fuel state seen elapsed
  rw [driveTail,driveAcc_eq]
  simp only [Nat.add_zero]

end DirectedFlowCutGap.CheckedDispatchWork
