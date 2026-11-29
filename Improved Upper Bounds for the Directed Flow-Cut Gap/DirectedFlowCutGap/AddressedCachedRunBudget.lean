import DirectedFlowCutGap.AddressedCachedController

/-! Compose the local work and physical growth of the addressed runner
through a complete fixed-program execution, including the last attempt. -/
namespace DirectedFlowCutGap.AddressedCachedRunBudget

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Represents ExtentWithin execute stepCells stepWork step_with_bounds)

@[gcongr] theorem cells_mono {E F H K B W : ℕ} (extent : E ≤ F) (size : H ≤ K) (word : B ≤ W) :
    stepCells E H B ≤ stepCells F K W := by
  unfold stepCells
  gcongr

@[gcongr] theorem work_mono {C P Q E F H K B W : ℕ}
    (physical : P ≤ Q) (extent : E ≤ F) (size : H ≤ K) (word : B ≤ W) :
    stepWork C P E H B ≤ stepWork C Q F K W := by
  unfold stepWork ImmutableReferenceSimulation.stepBound
  gcongr

private theorem event_count {C : ℕ} (p : Program C) (s : BitState C) (r : Result Bits C)
    (ran : ImmutableReferenceSimulation.tick p s = some r) : r.events.length ≤ 1 := by
  cases opcode : p s.pc <;> simp only [ImmutableReferenceSimulation.tick,opcode] at ran
  all_goals first
    | cases ran <;> simp [allocate]
    | split at ran
      all_goals cases ran
      all_goals simp

def extentLimit (H E t : ℕ) : ℕ := E+t*(3*(H+t)+11)

def physicalLimit (H B P E t : ℕ) : ℕ :=
  P+(t+1)*stepCells (extentLimit H E t) (H+t) (B+t)

def paidLimit (C H B P E t : ℕ) : ℕ :=
  (t+1)*(stepWork C (physicalLimit H B P E t) (extentLimit H E t) (H+t) (B+t)+12)

@[gcongr] theorem extentLimit_mono {H H' E E' t t' : ℕ}
    (size : H ≤ H') (extent : E ≤ E') (steps : t ≤ t') :
    extentLimit H E t ≤ extentLimit H' E' t' := by
  unfold extentLimit
  gcongr

@[gcongr] theorem physicalLimit_mono {H H' B B' P P' E E' t t' : ℕ}
    (size : H ≤ H') (word : B ≤ B') (phys : P ≤ P') (extent : E ≤ E') (steps : t ≤ t') :
    physicalLimit H B P E t ≤ physicalLimit H' B' P' E' t' := by
  unfold physicalLimit
  gcongr

@[gcongr] theorem paidLimit_mono {C H H' B B' P P' E E' t t' : ℕ}
    (size : H ≤ H') (word : B ≤ B') (phys : P ≤ P') (extent : E ≤ E') (steps : t ≤ t') :
    paidLimit C H B P E t ≤ paidLimit C H' B' P' E' t' := by
  unfold paidLimit
  gcongr

set_option maxHeartbeats 1200000 in
private theorem run_with_caps {C H B E t pay : ℕ} {p : Program C} {s out : BitState C}
    {events : List Event} (run : Run p t pay s events out)
    (stopped : ImmutableReferenceSimulation.tick p out = none) (bounded : s.Bounded H B)
    (m : Machine C) (related : Represents m s) (extent : ExtentWithin m E) (fuel : ℕ) (enough : t ≤ fuel)
    (capH capB capE capP : ℕ) (logical : H+t ≤ capH) (word : B+t ≤ capB)
    (value : E+t*(3*capH+11) ≤ capE)
    (physical : m.physical.records+(t+1)*stepCells capE capH capB ≤ capP) :
    ∃ result fresh, execute p fuel m = some result ∧ Represents result.state out ∧
      result.events = events ∧ result.state.physical.heap = m.physical.heap++fresh ∧
      result.state.physical.records ≤ capP ∧ ExtentWithin result.state (capE+3*capH+11) ∧
      result.operations ≤ (t+1)*(stepWork C capP capE capH capB+12) := by
  induction run generalizing H B E m fuel with
  | done s =>
    obtain ⟨first,fresh,ran,agrees,heap,resources⟩ := step_with_bounds p m s related bounded
    rw [stopped] at agrees
    obtain ⟨closed,_,kept⟩ := agrees
    obtain ⟨retained,space,fee⟩ := resources E extent
    have hH : H ≤ capH := by omega
    have hB : B ≤ capB := by omega
    have hE : E ≤ capE := by simp only [Nat.zero_mul,Nat.add_zero] at value; exact value
    have hP : m.physical.records ≤ capP := (Nat.le_add_right _ _).trans physical
    have heapBound := cells_mono hE hH hB
    have time := fee.trans (work_mono hP hE hH hB)
    have valid := retained.mono (show E+3*H+11 ≤ capE+3*capH+11 by omega)
    refine ⟨⟨first.state,[],first.operations+8⟩,fresh,?_,kept,rfl,heap,?_,valid,?_⟩
    · cases fuel <;> simp only [execute,ran,Option.bind_some,closed,Bool.false_eq_true,ite_false]
    · simp only [Nat.zero_add,Nat.one_mul] at physical
      change first.state.physical.records ≤ capP
      omega
    · change first.operations+8 ≤ 1*(stepWork C capP capE capH capB+12)
      simp only [Nat.one_mul]
      omega
  | @step s out first t pay events ran remainder ih =>
    obtain ⟨low,localHeap,took,agrees,heap,resources⟩ := step_with_bounds p m s related bounded
    rw [ran] at agrees
    obtain ⟨active,effects,keep⟩ := agrees
    obtain ⟨retained,space,fee⟩ := resources E extent
    have reached := (tick_controlled bounded ran).1
    have hH : H ≤ capH := by omega
    have hB : B ≤ capB := by omega
    have hE : E ≤ capE := (Nat.le_add_right _ _).trans value
    have hP : m.physical.records ≤ capP := (Nat.le_add_right _ _).trans physical
    have localCells := cells_mono hE hH hB
    have localWork := fee.trans (work_mono hP hE hH hB)
    have suffixExtent : E+3*H+11+t*(3*capH+11) ≤ capE := by
      rw [Nat.add_mul,Nat.one_mul] at value
      omega
    have suffixSpace : low.state.physical.records+(t+1)*stepCells capE capH capB ≤ capP := by
      rw [Nat.add_mul,Nat.one_mul] at physical
      omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨tail,fresh,after,represented,rest,shape,finalSpace,finalExtent,tailWork⟩ :=
        ih stopped reached low.state keep retained fuel (by omega) (by omega) (by omega) suffixExtent suffixSpace
      refine ⟨⟨tail.state,low.events++tail.events,low.operations+tail.operations+4*low.events.length+8⟩,
        localHeap++fresh,?_,represented,?_,?_,finalSpace,finalExtent,?_⟩
      · simp only [execute,took,Option.bind_some,active,ite_true,after,Option.map_some]
      · rw [effects,rest]
      · rw [shape,heap,List.append_assoc]
      · have events := event_count p s first ran
        rw [← effects] at events
        change low.operations+tail.operations+4*low.events.length+8 ≤
          (t+1+1)*(stepWork C capP capE capH capB+12)
        rw [Nat.add_mul,Nat.one_mul]
        omega

/-- A terminating reference run gives the same completed addressed trace.
Its polynomial envelope accounts for physical growth, normalized logical
extent, all reached instructions and the final stopped attempt. -/
theorem execute_paid {C H B E t pay : ℕ} {p : Program C} {s out : BitState C}
    {events : List Event} (run : Run p t pay s events out)
    (stopped : ImmutableReferenceSimulation.tick p out = none) (bounded : s.Bounded H B)
    (m : Machine C) (related : Represents m s) (extent : ExtentWithin m E) (fuel : ℕ) (enough : t ≤ fuel) :
    ∃ result fresh, execute p fuel m = some result ∧ Represents result.state out ∧
      result.events = events ∧ result.state.physical.heap = m.physical.heap++fresh ∧
      result.state.physical.records ≤ physicalLimit H B m.physical.records E t ∧
      ExtentWithin result.state (extentLimit H E t+3*(H+t)+11) ∧
      result.operations ≤ paidLimit C H B m.physical.records E t :=
  run_with_caps run stopped bounded m related extent fuel enough (H+t) (B+t) (extentLimit H E t)
    (physicalLimit H B m.physical.records E t) le_rfl le_rfl le_rfl le_rfl

end DirectedFlowCutGap.AddressedCachedRunBudget
