import DirectedFlowCutGap.AddressedCompactPackedImport
import DirectedFlowCutGap.PaidTotalRawGraphExecution

/-! Run the compact hard-round table with the proof-erased termination witness
and check the original literal tape against its actual request events. -/
namespace DirectedFlowCutGap.AddressedCompactPackedDispatch

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine)
open AddressedCompactController (Represents ExtentWidth)
open AddressedCompactResourcePolynomial (recordLimit runLimit recordLimit_nat runLimit_nat recordLimit_mono runLimit_mono)
open RetainedGridState (PairFlags)
open RawGraphControllerProgram (program instructionBound)

private theorem ready {n L H B : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    (positive : 0<L) {m : Machine 26704} (represented : Represents m packed) :
    Acc (AddressedCompactExecution.Next program) m := by
  obtain ⟨k,within,q,events,out,trace,stopped⟩ := PaidTotalRawGraphExecution.complete_trace data positive
  obtain ⟨result,_,ran,_⟩ := AddressedCompactExecution.execute_spec trace stopped m represented _ within
  exact AddressedCompactExecution.ready_of_execute ran

def executeLoaded {n L H B : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    (positive : 0<L) (m : Machine 26704) (represented : Represents m packed) : Option (Machine 26704) × ℕ :=
  AddressedGuardedRun.guard m.physical.source
    (AddressedCompactExecution.executeTotal program ⟨m,ready data positive represented⟩)

attribute [local irreducible] RawGraphControllerProgram.program RawGraphControllerProgram.instructionBound in
set_option maxHeartbeats 950000 in
theorem executeLoaded_spec {n L H B E A : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    (positive : 0<L) (m : Machine 26704) (represented : Represents m packed) (extent : ExtentWidth m E)
    (base : m.base.length ≤ A) :
    let fuel := instructionBound n L H trials
    let result := executeLoaded data positive m represented
    let legacy := GuardedReferenceExecution.execute program (fuel+1) packed 0
    ∃ last logical, Represents last logical ∧ logical.Bounded (H+fuel) (B+fuel) ∧
      result.1=(if legacy.isSome then some last else none) ∧
      legacy.map Prod.fst=(if result.1.isSome then some logical else none) ∧
      result.2 ≤ runLimit 26704 m.physical.records A E H B fuel+8*(fuel+1)+8 ∧
      last.physical.records ≤ recordLimit m.physical.records A E H B fuel ∧ last.base.length ≤ A := by
  dsimp only
  let fuel := instructionBound n L H trials
  let legacy := GuardedReferenceExecution.execute program (fuel+1) packed 0
  obtain ⟨k,within,q,events,out,trace,stopped⟩ := PaidTotalRawGraphExecution.complete_trace data positive
  obtain ⟨result,_,ran,related,ordered,_,sameBase,_,records,paid⟩ := AddressedCompactExecution.execute_metered
    trace stopped m represented fuel within data.bounded extent base
  have compact := AddressedCompactExecution.total_matches ⟨m,ready data positive represented⟩ ran
  have execution : executeLoaded data positive m represented=AddressedGuardedRun.guard m.physical.source (some result) := by
    simp only [executeLoaded,compact]
  have bounded : out.Bounded (H+fuel) (B+fuel) := reached_bounded trace data.bounded within
  have cappedRecords : result.state.physical.records ≤ recordLimit m.physical.records A E H B k := by
    rwa [recordLimit_nat]
  have cappedWork : result.operations ≤ runLimit 26704 m.physical.records A E H B k := by
    rwa [runLimit_nat,recordLimit_nat]
  obtain ⟨checked,control⟩ := AddressedGuardedRun.guard_spec m.physical.source result
  rw [ordered] at checked
  have projected : (AddressedGuardedRun.guard m.physical.source (some result)).1=
      (if GuardedReferenceExecution.requestCount events ≤ packed.source.length then some result.state else none) :=
    checked.trans (by rw [represented.tape])
  rw [ordered] at control
  have old := GuardedReferenceExecution.execute_eq trace
    ((ImmutableReferenceTerminal.attempt_result program out).trans stopped) (fuel+1) 0 (Nat.lt_succ_of_le within)
  rw [execution]
  refine ⟨result.state,out,related,bounded,?_,?_,?_,
    cappedRecords.trans (recordLimit_mono _ _ _ _ _ within),sameBase ▸ base⟩
  · change _=(if legacy.isSome then some result.state else none)
    rw [projected]
    unfold legacy
    rw [old]
    split <;> rfl
  · change legacy.map Prod.fst=(if (AddressedGuardedRun.guard m.physical.source (some result)).1.isSome then some out else none)
    rw [projected]
    unfold legacy
    rw [old]
    split <;> rfl
  · have charge := cappedWork.trans (runLimit_mono _ _ _ _ _ _ within)
    have size := (AddressedGuardedRun.trace_events_le trace).trans within
    have validation := Nat.mul_le_mul_left 8 (Nat.add_le_add_right size 1)
    exact control.trans (Nat.add_le_add_right (Nat.add_le_add charge validation) 8)

end DirectedFlowCutGap.AddressedCompactPackedDispatch
