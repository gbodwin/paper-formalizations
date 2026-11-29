import DirectedFlowCutGap.AddressedPackedStateImport
import DirectedFlowCutGap.AddressedGuardedRun
import DirectedFlowCutGap.TotalAddressedExecution
import DirectedFlowCutGap.PaidTotalRawGraphExecution

/-! Execute the fixed packed rounding table on an actual addressed input.
The existing bounded trace certifies termination. The executable needs the
literal tape and retained input only. -/
namespace DirectedFlowCutGap.AddressedPackedDispatch

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Represents ExtentWithin)
open RetainedGridState (PairFlags)
open RawGraphControllerProgram (program instructionBound)
open AddressedCachedRunBudget (paidLimit physicalLimit extentLimit)

private theorem ready {n L H B E : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    (positive : 0<L) {m : Machine 26704}
    (related : Represents m packed) (extent : ExtentWithin m E) :
    Acc (TotalAddressedExecution.Next program) m := by
  obtain ⟨k,within,q,events,out,trace,stopped⟩ := PaidTotalRawGraphExecution.complete_trace data positive
  obtain ⟨run,_,executed,_⟩ :=
    AddressedCachedRunBudget.execute_paid trace stopped data.bounded m related extent _ within
  exact TotalAddressedExecution.ready_of_execute executed

/-- Execute the packed table without calculating the numerical fuel. Check
the original tape only against the sequence of actual request events. -/
def executeLoaded {n L H B E : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    (positive : 0<L) (m : Machine 26704) (related : Represents m packed) (extent : ExtentWithin m E) :
    Option (Machine 26704) × ℕ :=
  AddressedGuardedRun.guard m.physical.source
    (TotalAddressedExecution.execute program ⟨m,ready data positive related extent⟩)

def extentAfter (H E steps : ℕ) : ℕ := extentLimit H E steps+3*(H+steps)+11

attribute [local irreducible] RawGraphControllerProgram.program RawGraphControllerProgram.instructionBound in
set_option maxHeartbeats 850000 in
theorem executeLoaded_spec {n L H B E : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    (positive : 0<L) (m : Machine 26704) (related : Represents m packed) (extent : ExtentWithin m E) :
    let fuel := instructionBound n L H trials
    let result := executeLoaded data positive m related extent
    let legacy := GuardedReferenceExecution.execute program (fuel+1) packed 0
    ∃ last logical, Represents last logical ∧ logical.Bounded (H+fuel) (B+fuel) ∧
      result.1 = (if legacy.isSome then some last else none) ∧
      legacy.map Prod.fst = (if result.1.isSome then some logical else none) ∧
      result.2 ≤ paidLimit 26704 H B m.physical.records E fuel+8*(fuel+1)+8 ∧
      last.physical.records ≤ physicalLimit H B m.physical.records E fuel ∧
      ExtentWithin last (extentAfter H E fuel) := by
  dsimp only
  let fuel := instructionBound n L H trials
  let reference := GuardedReferenceExecution.execute program (fuel+1) packed 0
  obtain ⟨k,within,q,events,out,trace,stopped⟩ := PaidTotalRawGraphExecution.complete_trace data positive
  have bounded : out.Bounded (H+fuel) (B+fuel) := reached_bounded trace data.bounded within
  obtain ⟨ex,_,observed,_⟩ := AddressedCachedRunBudget.execute_paid trace stopped data.bounded m related extent fuel within
  have total := TotalAddressedExecution.matches_execute ⟨m,ready data positive related extent⟩ observed
  have execution : executeLoaded data positive m related extent = AddressedGuardedRun.execute program fuel m := by
    simp only [executeLoaded,AddressedGuardedRun.execute,total,observed]
  obtain ⟨last,retained,checked,result,work,records,lastExtent⟩ :=
    AddressedGuardedRun.execute_spec trace stopped data.bounded m related extent fuel within
      (AddressedGuardedRun.trace_events_le trace)
  rw [execution]
  refine ⟨last,out,retained,bounded,?_,result,?_,?_,?_⟩
  · change _ = if reference.isSome then some last else none
    rw [checked]
    have old := GuardedReferenceExecution.execute_eq trace
      ((ImmutableReferenceTerminal.attempt_result program out).trans stopped) (fuel+1) 0 (Nat.lt_succ_of_le within)
    unfold reference
    rw [old]
    split <;> rfl
  · have p : paidLimit 26704 H B m.physical.records E k ≤ paidLimit 26704 H B m.physical.records E fuel :=
      AddressedCachedRunBudget.paidLimit_mono le_rfl le_rfl le_rfl le_rfl within
    have scan := Nat.mul_le_mul_left 8 (Nat.add_le_add_right within 1)
    exact work.trans (Nat.add_le_add_right (Nat.add_le_add p scan) 8)
  · exact records.trans (AddressedCachedRunBudget.physicalLimit_mono le_rfl le_rfl le_rfl le_rfl within)
  · have e := AddressedCachedRunBudget.extentLimit_mono (H:=H) (E:=E) le_rfl le_rfl within
    exact lastExtent.mono (Nat.add_le_add_right (Nat.add_le_add e (Nat.mul_le_mul_left 3 (Nat.add_le_add_left within H))) 11)

end DirectedFlowCutGap.AddressedPackedDispatch
