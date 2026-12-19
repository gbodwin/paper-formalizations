import DirectedFlowCutGap.RetrySnapshotTape
import DirectedFlowCutGap.PhysicalPrefixEnvelope

/-! Polynomial bound on all three transfer programs' instruction-boundary
snapshots across a whole graph sample. No probability of failure is spent. -/
namespace DirectedFlowCutGap.RetrySnapshotBudget
open BinaryArithmetic (Bits value)
open PhysicalPrefixChecked (checked vertex edge)
open PrefixStateLoop (Trace)
open CompactPrefixLoop (Probe)
open PhysicalCoverAccess (Read)
open CompactTapeBudget (allowance)
open CompactTapeRequest (request formula)
open BinaryBudgetExpression (widthCoefficient)
open RetrySnapshotTape (replay reconstruct)
open Polynomial

noncomputable def poly : Polynomial ℕ :=
  (allowance X+1)*RetrySnapshots.bound (C (widthCoefficient formula)*(X+1+1)+allowance X)

private theorem evaluated (x : ℕ) :
    poly.eval x = (allowance x+1)*RetrySnapshots.bound
      (widthCoefficient formula*(x+1+1)+allowance x) := by
  simp only [poly,RetrySnapshots.bound,RetrySnapshots.readBudget,PhysicalPrefixWrite.heap,
    MachineSnapshots.budget,MachineSnapshots.allowance,eval_add,eval_mul,eval_one,eval_zero,
    eval_ofNat,eval_X,eval_C,CompactTapeBudget.eval]

def record {A : Type} (input : Read A) (s k : Bits) (r : Trace) : Option (List ℕ) :=
  match input.1 with
  | none => some []
  | some _ => replay (request s k).1 [] r.report.tape

def Fits {A : Type} (input : Read A) (s k : Bits) (r : Trace) :=
  ∃ rows, record input s k r = some rows ∧
    rows.length = (if input.1.isSome then r.report.tape.length+1 else 0) ∧
    rows.sum ≤ poly.eval (s.length+k.length+value k)

attribute [local irreducible] formula allowance in
theorem fits {A : Type} (bit : PMF Bool) (input : Read A) (probe : Probe)
    (s k : Bits) (r : Trace) (mem : r ∈ (checked bit input probe s k).support) :
    Fits input s k r := by
  have history := PhysicalPrefixEnvelope.certified bit input probe s k r mem
  let x := s.length+k.length+value k
  cases h : input.1 with
  | none => exact ⟨[],by simp [record,h],by simp [h],by simp⟩
  | some a =>
    simp only [PhysicalPrefixEnvelope.Certified,h] at history
    obtain ⟨_,_,_,_,hist,_,_⟩ := history
    obtain ⟨num,width,_⟩ := CompactTapeRequest.spec s k
    have large : s.length+value k ≤ x := by unfold x; omega
    have wide : s.length+k.length ≤ x := by unfold x; omega
    have cap : value (request s k).1 ≤ allowance x := by
      rw [num,← CompactTapeBudget.eval,← CompactTapeBudget.eval x]
      exact PhysicalIntegerRoundingCost.eval_mono _ large
    have w : (request s k).1.length ≤ widthCoefficient formula*(x+1+1) := width.trans (by gcongr)
    obtain ⟨suffix,rows,tape,done,len,count,bill⟩ :=
      reconstruct hist (N:=allowance x) (by rw [List.length_nil,Nat.zero_add]; exact cap) w
    rw [List.nil_append] at tape
    refine ⟨rows,by simp only [record,h,tape,done],by simpa only [h,Option.isSome_some,ite_true] using len,?_⟩
    rw [evaluated]
    exact bill.trans (Nat.mul_le_mul_right _ (count.trans (Nat.add_le_add_right cap 1)))

theorem both (bit : PMF Bool) (s k : Bits) :
    (∀ r ∈ (vertex bit s k).support, Fits (AddressedCompactSourceInput.vertex s) s k r) ∧
    (∀ r ∈ (edge bit s k).support, Fits (AddressedCompactSourceInput.edge s) s k r) :=
  ⟨fits bit _ _ s k,fits bit _ _ s k⟩

end DirectedFlowCutGap.RetrySnapshotBudget
