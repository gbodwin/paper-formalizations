import DirectedFlowCutGap.PhysicalPrefixHistory
import DirectedFlowCutGap.PhysicalPrefixChecked

/-! A polynomial for the sum of the sizes of all completed transfer
heaps, even if the earlier ones are kept. The copy cost is that of one
explicit traversal of each of those heaps. -/
namespace DirectedFlowCutGap.PhysicalPrefixEnvelope
open BinaryArithmetic (Bits value)
open PhysicalPrefixHistory (History retained)
open PhysicalPrefixHeap (limit)
open PhysicalPrefixChecked (checked vertex edge)
open PhysicalPrefixLoop (run)
open PrefixStateLoop (Trace)
open CompactPrefixLoop (Probe)
open PhysicalCoverAccess (Read)
open CompactTapeBudget (allowance)
open CompactTapeRequest (request formula)
open BinaryBudgetExpression (widthCoefficient)
open Polynomial

def budget {R : Type*} [Semiring R] (N W : R) :=
  let h := limit (W+N)
  (N+1)*h + (N+1)*(h*(2*h+3)) + (N+1)*(10*(h+1)^2)

noncomputable def poly : Polynomial ℕ :=
  budget (allowance X) (C (widthCoefficient formula)*(X+1+1))

private theorem evaluated (x : ℕ) :
    poly.eval x = budget (allowance x) (widthCoefficient formula*(x+1+1)) := by
  simp only [poly,budget,limit,PhysicalPrefixWrite.heap,eval_add,eval_mul,eval_one,
    eval_ofNat,eval_X,eval_C,eval_pow,CompactTapeBudget.eval]

def Certified {A : Type} (input : Read A) (probe : Probe) (s k : Bits) (r : Trace) (B : ℕ) : Prop :=
  match input.1 with
  | none => r.report.tape = [] ∧ r.report.frame = none ∧ r.storage = 4
  | some _ => ∃ cells bits copying fee,
      History probe (request s k).1 [] r.report.tape r.report.frame
        (r.report.tape.length+1) cells bits copying fee ∧
      cells + bits + copying ≤ B ∧ r.storage = fee + 4

attribute [local irreducible] formula allowance in
theorem certified {A : Type} (bit : PMF Bool) (input : Read A) (probe : Probe)
    (s k : Bits) (r : Trace) (mem : r ∈ (checked bit input probe s k).support) :
    Certified input probe s k r (poly.eval (s.length+k.length+value k)) := by
  let x := s.length+k.length+value k
  change Certified input probe s k r (poly.eval x)
  cases h : input.1 with
  | none =>
    simp only [checked,h] at mem
    change r ∈ (PMF.pure _).support at mem
    rw [PMF.support_pure,Set.mem_singleton_iff] at mem
    subst r
    simp only [Certified,h,and_self]
  | some a =>
    simp only [checked,h] at mem
    change r ∈ ((run bit probe s k).map _).support at mem
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
    obtain ⟨num,width,_⟩ := CompactTapeRequest.spec s k
    have large : s.length+value k ≤ x := by unfold x; omega
    have wide : s.length+k.length ≤ x := by unfold x; omega
    have cap : value (request s k).1 ≤ allowance x := by
      rw [num,← CompactTapeBudget.eval,← CompactTapeBudget.eval x]
      exact PhysicalIntegerRoundingCost.eval_mono _ large
    have w : (request s k).1.length ≤ widthCoefficient formula*(x+1+1) := width.trans (by gcongr)
    obtain ⟨count,c,b,p,f,history,number,steps,slots,words,copy,fee⟩ :=
      retained (N:=allowance x) bit probe (request s k).1 [] ((request s k).2+4) 0
        (by rw [List.length_nil,Nat.zero_add]; exact cap) w t ht
    rw [List.length_nil,Nat.add_zero] at number
    rw [Nat.zero_add] at fee
    have count_le := steps.trans (Nat.add_le_add_right cap 1)
    rw [evaluated]
    simp only [Certified,h,PrefixStateChecked.charged,CompactCheckedPrefix.addFee]
    refine ⟨c,b,p,f,number ▸ history,?_,congrArg (· + 4) fee⟩
    exact Nat.add_le_add (Nat.add_le_add
      (slots.trans (Nat.mul_le_mul_right _ count_le))
      (words.trans (Nat.mul_le_mul_right _ count_le)))
      (copy.trans (Nat.mul_le_mul_right _ count_le))

theorem both (bit : PMF Bool) (s k : Bits) :
    (∀ r ∈ (vertex bit s k).support, Certified (AddressedCompactSourceInput.vertex s)
      (CompactBinarySolver.vertex s k) s k r (poly.eval (s.length+k.length+value k))) ∧
    (∀ r ∈ (edge bit s k).support, Certified (AddressedCompactSourceInput.edge s)
      (CompactBinarySolver.edge s k) s k r (poly.eval (s.length+k.length+value k))) :=
  ⟨certified bit _ _ s k,certified bit _ _ s k⟩

end DirectedFlowCutGap.PhysicalPrefixEnvelope
