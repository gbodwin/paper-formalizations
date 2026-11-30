import DirectedFlowCutGap.AddressedCachedRunBudget
import DirectedFlowCutGap.GuardedReferenceExecution

/-! Validate actual input consumption in an addressed run. The prefix check
visits only the bits requested by the program, even for a long supplied tape. -/
namespace DirectedFlowCutGap.AddressedGuardedRun

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedCachedController (Machine Execution Represents ExtentWithin)
open GuardedReferenceExecution (requestCount)
open AddressedCachedRunBudget (paidLimit physicalLimit extentLimit)

private def checks : List Event → Bits → Bool × ℕ
  | [], _ => (true,4)
  | .emit _::tail, tape =>
      let rest := checks tail tape
      (rest.1,rest.2+4)
  | .request _::_, [] => (false,4)
  | .request _::tail, _::tape =>
      let rest := checks tail tape
      (rest.1,rest.2+8)

private theorem checks_value (events : List Event) (tape : Bits) :
    (checks events tape).1 = true ↔ requestCount events ≤ tape.length := by
  induction events generalizing tape with
  | nil => simp [checks,requestCount]
  | cons event tail ih =>
    cases event with
    | emit bit => simp only [checks,requestCount,ih]
    | request bit =>
      cases tape with
      | nil => simp [checks,requestCount]
      | cons b tape => simp only [checks,requestCount,List.length_cons,Nat.succ_le_succ_iff,ih]

private theorem checks_paid (events : List Event) (tape : Bits) :
    (checks events tape).2 ≤ 8*(events.length+1) := by
  induction events generalizing tape with
  | nil => simp [checks]
  | cons event tail ih =>
    cases event with
    | emit bit =>
      have bound := ih tape
      simp only [checks,List.length_cons]
      omega
    | request bit =>
      cases tape with
      | nil => simp only [checks,List.length_cons]; omega
      | cons b tape =>
        have bound := ih tape
        simp only [checks,List.length_cons]
        omega

def guard {C : ℕ} (tape : Bits) : Option (Execution C) → Option (Machine C) × ℕ
  | none => (none,8)
  | some run =>
      let enough := checks run.events tape
      (if enough.1 then some run.state else none,run.operations+enough.2+8)

theorem guard_spec {C : ℕ} (tape : Bits) (run : Execution C) :
    (guard tape (some run)).1=(if requestCount run.events≤tape.length then some run.state else none) ∧
      (guard tape (some run)).2≤run.operations+8*(run.events.length+1)+8 := by
  simp only [guard,checks_value]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add_left (checks_paid run.events tape) _) 8⟩

def execute {C : ℕ} (p : Program C) (fuel : ℕ) (initial : Machine C) : Option (Machine C) × ℕ :=
  guard initial.physical.source (AddressedCachedController.execute p fuel initial)

private theorem tick_one {C : ℕ} (p : Program C) (s : BitState C) (r : Result Bits C)
    (ran : tick p s = some r) : r.events.length ≤ 1 := by
  cases opcode : p s.pc <;> simp only [tick,opcode] at ran
  all_goals first
    | cases ran <;> simp [allocate]
    | split at ran
      all_goals cases ran
      all_goals simp

theorem trace_events_le {C k pay : ℕ} {p : Program C} {s out : BitState C} {events : List Event}
    (trace : Run p k pay s events out) : events.length ≤ k := by
  induction trace with
  | done => decide
  | step ran _ later =>
    have emitted := tick_one _ _ _ ran
    simp only [List.length_append]
    omega

set_option maxHeartbeats 650000 in
theorem execute_spec {C H B E k cost : ℕ} {p : Program C} {s out : BitState C} {events : List Event}
    (trace : Run p k cost s events out) (stop : tick p out = none) (bounded : s.Bounded H B)
    (initial : Machine C) (related : Represents initial s) (extent : ExtentWithin initial E)
    (fuel : ℕ) (enough : k ≤ fuel) (emits : events.length ≤ k) :
    ∃ last,
      Represents last out ∧
      (execute p fuel initial).1 = (if requestCount events ≤ s.source.length then some last else none) ∧
      (GuardedReferenceExecution.execute p (fuel+1) s 0).map Prod.fst =
        (if (execute p fuel initial).1.isSome then some out else none) ∧
      (execute p fuel initial).2 ≤ paidLimit C H B initial.physical.records E k+8*(k+1)+8 ∧
      last.physical.records ≤ physicalLimit H B initial.physical.records E k ∧
      ExtentWithin last (extentLimit H E k+3*(H+k)+11) := by
  obtain ⟨result,_,ran,retained,same,_,records,finalExtent,meter⟩ :=
    AddressedCachedRunBudget.execute_paid trace stop bounded initial related extent fuel enough
  have projected : (execute p fuel initial).1 =
      (if requestCount events ≤ s.source.length then some result.state else none) := by
    rw [execute,ran]
    simp only [guard,same,related.tape,checks_value]
  have model := GuardedReferenceExecution.execute_eq trace
    ((attempt_result p out).trans stop) (fuel+1) 0 (Nat.lt_succ_of_le enough)
  refine ⟨result.state,retained,projected,?_,?_,records,finalExtent⟩
  · rw [model,projected]
    split <;> rfl
  · have read := (checks_paid events initial.physical.source).trans
      (Nat.mul_le_mul_left 8 (Nat.add_le_add_right emits 1))
    simp only [execute,ran,guard,same]
    omega

end DirectedFlowCutGap.AddressedGuardedRun
