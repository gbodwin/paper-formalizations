import DirectedFlowCutGap.EmittedFamilyMachine
import DirectedFlowCutGap.EmittedFamilyGuard

/-! The event stream, the input tape and the final physical source
suffice for the guarded output. No heap lookup follows the halt. -/
namespace DirectedFlowCutGap.EmittedFamilyAddressed
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedPackedStateImport (load load_spec loadedExtent loadedRecords importBudget)
open AddressedCachedRunBudget (paidLimit execute_paid)
open AddressedCachedController (execute)
open StoredCountExecution (cells)
open EmittedFamilyProgram (program)
open EmittedFamilyMachine (input gas ready terminal)
open EmittedFamilyGuard (collect)
open FusedFamilyRejection (result)
open FusedFamilySemantics (expected)

def join (answer : Bits × Bits) := answer.1 ++ answer.2

def dispatch (s : BitState 174) : Option Bits × ℕ :=
  match load s with
  | none => (none,8)
  | some built =>
    match execute program (gas s.heap.length) built.1 with
    | none => (none,built.2+8)
    | some run =>
      let out := collect run.state.physical.source run.events s.source
      (out.1,built.2+run.operations+out.2+8)

def limit (N : ℕ) : ℕ :=
  importBudget N N + paidLimit 174 (N+1) N (loadedRecords N N) (loadedExtent N) (gas N) +
    8*(gas N+1)+8

attribute [local irreducible] program load loadedRecords loadedExtent importBudget input
  paidLimit execute collect gas in
set_option maxHeartbeats 700000 in
theorem dispatch_spec {xs : List Bits} {tape x : Bits}
    (within : xs[value (result xs.length tape).index]? = some x) :
    let s := (input xs tape).1
    (dispatch s).1 = (expected xs tape).map join ∧ (dispatch s).2 ≤ limit (cells xs) := by
  let N := cells xs
  let s := (input xs tape).1
  let got := result xs.length tape
  obtain ⟨bound,size,_,_,quiet,_⟩ := ready xs tape
  obtain ⟨built,loaded,rep,extent,space,prep⟩ := load_spec s bound quiet
  rw [show s.heap.length = N from size] at extent space prep
  obtain ⟨t,q,out,enough,r,halt,_,suffix⟩ := terminal within
  rw [attempt_result] at halt
  obtain ⟨last,_,ran,after,effects,_,_,_,fee⟩ :=
    execute_paid r halt bound built.1 rep extent _ enough
  have paid : last.operations ≤ paidLimit 174 (N+1) N (loadedRecords N N) (loadedExtent N) (gas N) := by
    apply fee.trans
    gcongr
  obtain ⟨answer,cost⟩ := EmittedFamilyGuard.requests got.suffix x got.requests tape
  have withinFee := cost.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right
    ((AddressedGuardedRun.trace_events_le r).trans enough) 1))
  have src : s.source = tape := by unfold s input; rfl
  have sz : s.heap.length = N := size
  change (dispatch s).1 = (expected xs tape).map join ∧ (dispatch s).2 ≤ limit N
  change execute program (gas N) built.1 = some last at ran
  simp only [dispatch,loaded,sz,ran,after.tape,suffix,effects,src]
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prep paid) withinFee) 8⟩
  rw [answer]
  unfold expected got
  dsimp only
  split <;> simp only [within,Option.map_some,Option.map_none,join]

end DirectedFlowCutGap.EmittedFamilyAddressed
