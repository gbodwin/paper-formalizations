import DirectedFlowCutGap.PrefixStateBill
import DirectedFlowCutGap.CompactCheckedGuarantee

/-! A parser-guarded solver with two addressed words at every retry.
Projecting away the storage bill preserves the report, including
its original work, and its joint distribution with the consumed tape. -/
namespace DirectedFlowCutGap.PrefixStateChecked
open BinaryArithmetic (Bits value)
open CompactPrefixLoop (Probe)
open PhysicalCoverAccess (Read)
open CompactCheckedPrefix (addFee)
open PrefixStateLoop (Trace run)
open CompactFairWord (coin)
open CompactTapeBudget (allowance)
open CompactTapeRequest (request formula)
open BinaryBudgetExpression (widthCoefficient)
open Polynomial

def charged (t : Trace) (fee : ℕ) : Trace :=
  ⟨addFee fee t.report,t.storage + 4⟩

variable {M : Type → Type} [Monad M]

def checked {A : Type} (bit : M Bool) (input : Read A) (probe : Probe) (s k : Bits) :
    M Trace :=
  match input.1 with
  | none => pure ⟨⟨[],none,input.2+4⟩,4⟩
  | some _ => (fun t => charged t input.2) <$> run bit probe s k

def vertex (bit : M Bool) (s k : Bits) :=
  checked bit (ChargedSourceAssembly.vertex s) (CompactBinarySolver.vertex s k) s k

def edge (bit : M Bool) (s k : Bits) :=
  checked bit (ChargedSourceAssembly.edge s) (CompactBinarySolver.edge s k) s k

private theorem project [LawfulMonad M] {A : Type} (bit : M Bool)
    (input : Read A) (probe : Probe) (s k : Bits) :
    Trace.report <$> checked bit input probe s k =
      CompactCheckedPrefix.check input (fun _ => CompactPrefixLoop.run bit probe s k) := by
  cases h : input.1 with
  | none => simp only [checked,CompactCheckedPrefix.check,h,map_pure]
  | some a =>
    simp only [checked,CompactCheckedPrefix.check,h]
    rw [← PrefixStateRefinement.run_eq,Functor.map_map,Functor.map_map]
    rfl

theorem paired [LawfulMonad M] (bit : M Bool) (s k : Bits) :
    (Trace.report <$> vertex bit s k) = CompactCheckedPrefix.vertex bit s k ∧
    (Trace.report <$> edge bit s k) = CompactCheckedPrefix.edge bit s k :=
  ⟨project bit (ChargedSourceAssembly.vertex s) _ _ _,project bit (ChargedSourceAssembly.edge s) _ _ _⟩

noncomputable def overhead : Polynomial ℕ :=
  (allowance X + 1) * (PrefixStateStore.bound (C (widthCoefficient formula)*(X+1+1)) (allowance X)+8)+4

attribute [local irreducible] formula allowance in
theorem storage {A : Type} (bit : PMF Bool) (input : Read A) (probe : Probe)
    (s k : Bits) (r : Trace) (mem : r ∈ (checked bit input probe s k).support) :
    r.storage ≤ overhead.eval (s.length+k.length+value k) := by
  let x := s.length+k.length+value k
  change r.storage ≤ overhead.eval x
  simp only [overhead,eval_add,eval_mul,eval_one,eval_ofNat,eval_X,eval_C,CompactTapeBudget.eval,
    PrefixStateStore.bound]
  cases h : input.1 with
  | none =>
    simp only [checked,h] at mem
    change r ∈ (PMF.pure _).support at mem
    rw [PMF.support_pure,Set.mem_singleton_iff] at mem
    subst r
    exact Nat.le_add_left ..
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
    have fee := PrefixStateBill.storage (N:=allowance x) bit probe (request s k).1 [] ((request s k).2+4) 0
      (by rw [List.length_nil,Nat.zero_add]; exact cap) w t ht
    rw [Nat.zero_add] at fee
    exact Nat.add_le_add_right (fee.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right cap 1))) 4

theorem all_inputs : ∃ p : Polynomial ℕ, ∀ s k : Bits,
    (∀ r ∈ (vertex coin s k).support, r.report.work + r.storage ≤ p.eval (s.length+k.length+value k)) ∧
    (∀ r ∈ (edge coin s k).support, r.report.work + r.storage ≤ p.eval (s.length+k.length+value k)) := by
  obtain ⟨p,h⟩ := CompactCheckedPrefix.all_inputs
  refine ⟨p+overhead,fun s k => ?_⟩
  obtain ⟨v,e⟩ := paired coin s k
  simp only [eval_add]
  constructor
  · intro r mem
    apply Nat.add_le_add ((h s k).1 r.report ?_) (storage coin (ChargedSourceAssembly.vertex s)
      (CompactBinarySolver.vertex s k) s k r mem)
    rw [← v]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨r,mem,rfl⟩
  · intro r mem
    apply Nat.add_le_add ((h s k).2 r.report ?_) (storage coin (ChargedSourceAssembly.edge s)
      (CompactBinarySolver.edge s k) s k r mem)
    rw [← e]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨r,mem,rfl⟩

end DirectedFlowCutGap.PrefixStateChecked
