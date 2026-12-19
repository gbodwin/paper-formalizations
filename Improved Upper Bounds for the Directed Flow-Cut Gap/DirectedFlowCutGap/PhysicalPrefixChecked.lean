import DirectedFlowCutGap.PhysicalPrefixBill
import DirectedFlowCutGap.PrefixAddressedParser

/-! Use the physical two-word transfer and the addressed graph parser.
The report includes the original work. Only its separate storage bill changes. -/
namespace DirectedFlowCutGap.PhysicalPrefixChecked
open BinaryArithmetic (Bits value)
open CompactPrefixLoop (Probe)
open PhysicalCoverAccess (Read)
open CompactCheckedPrefix (addFee)
open PrefixStateLoop (Trace)
open PhysicalPrefixLoop (run)
open PrefixStateChecked (charged)
open CompactFairWord (coin)
open CompactTapeBudget (allowance)
open CompactTapeRequest (request formula)
open BinaryBudgetExpression (widthCoefficient)
open Polynomial

variable {M : Type → Type} [Monad M]

def checked {A : Type} (bit : M Bool) (input : Read A) (probe : Probe) (s k : Bits) :
    M Trace :=
  match input.1 with
  | none => pure ⟨⟨[],none,input.2+4⟩,4⟩
  | some _ => (fun t => charged t input.2) <$> run bit probe s k

def vertex (bit : M Bool) (s k : Bits) :=
  checked bit (AddressedCompactSourceInput.vertex s) (CompactBinarySolver.vertex s k) s k

def edge (bit : M Bool) (s k : Bits) :=
  checked bit (AddressedCompactSourceInput.edge s) (CompactBinarySolver.edge s k) s k

private theorem project [LawfulMonad M] {A : Type} (bit : M Bool)
    (input : Read A) (probe : Probe) (s k : Bits) :
    Trace.report <$> checked bit input probe s k =
      Trace.report <$> PrefixStateChecked.checked bit input probe s k := by
  cases h : input.1 with
  | none => simp only [checked,PrefixStateChecked.checked,h]
  | some a =>
    simp only [checked,PrefixStateChecked.checked,h,Functor.map_map]
    have eq := (PhysicalPrefixLoop.run_eq bit probe s k).trans
      (PrefixStateRefinement.run_eq bit probe s k).symm
    have joint := congrArg (fun z => CompactCheckedPrefix.addFee input.2 <$> z) eq
    simp only [Functor.map_map] at joint
    exact joint

theorem paired [LawfulMonad M] (bit : M Bool) (s k : Bits) :
    (Trace.report <$> vertex bit s k) = (Trace.report <$> PrefixAddressedParser.vertex bit s k) ∧
    (Trace.report <$> edge bit s k) = (Trace.report <$> PrefixAddressedParser.edge bit s k) :=
  ⟨project bit (AddressedCompactSourceInput.vertex s) _ _ _,project bit (AddressedCompactSourceInput.edge s) _ _ _⟩

private theorem eval_bound (p : Polynomial ℕ) (x : ℕ) :
    (PhysicalPrefixRead.bound p).eval x = PhysicalPrefixRead.bound (p.eval x) := by
  simp only [eval_add,eval_mul,eval_zero,eval_one,eval_ofNat,eval_pow,PhysicalPrefixRead.bound,
    PhysicalPrefixRead.readCharge,PhysicalPrefixWrite.budget,PhysicalPrefixWrite.charge,
    PhysicalPrefixWrite.heap]

noncomputable def overhead : Polynomial ℕ :=
  (allowance X + 1) * (PhysicalPrefixRead.bound (C (widthCoefficient formula)*(X+1+1)+allowance X)+8)+4

attribute [local irreducible] formula allowance in
theorem storage {A : Type} (bit : PMF Bool) (input : Read A) (probe : Probe)
    (s k : Bits) (r : Trace) (mem : r ∈ (checked bit input probe s k).support) :
    r.storage ≤ overhead.eval (s.length+k.length+value k) := by
  let x := s.length+k.length+value k
  change r.storage ≤ overhead.eval x
  simp only [overhead,eval_add,eval_mul,eval_one,eval_ofNat,eval_X,eval_C,CompactTapeBudget.eval,
    eval_bound]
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
    have fee := PhysicalPrefixBill.storage (N:=allowance x) bit probe (request s k).1 [] ((request s k).2+4) 0
      (by rw [List.length_nil,Nat.zero_add]; exact cap) w t ht
    rw [Nat.zero_add] at fee
    exact Nat.add_le_add_right (fee.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right cap 1))) 4

private theorem report_work {p q : PMF Trace} {x : ℕ}
    (eq : (Trace.report <$> p) = (Trace.report <$> q))
    (bound : ∀ t ∈ q.support, t.report.work+t.storage ≤ x)
    (r : Trace) (mem : r ∈ p.support) : r.report.work ≤ x := by
  have h : r.report ∈ (p.map Trace.report).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨r,mem,rfl⟩
  change p.map Trace.report = q.map Trace.report at eq
  rw [eq,PMF.mem_support_map_iff] at h
  obtain ⟨t,ht,same⟩ := h
  rw [← same]
  exact (Nat.le_add_right ..).trans (bound t ht)

theorem all_inputs : ∃ p : Polynomial ℕ, ∀ s k : Bits,
    (∀ r ∈ (vertex coin s k).support, r.report.work + r.storage ≤ p.eval (s.length+k.length+value k)) ∧
    (∀ r ∈ (edge coin s k).support, r.report.work + r.storage ≤ p.eval (s.length+k.length+value k)) := by
  obtain ⟨p,h⟩ := PrefixAddressedParser.all_inputs
  refine ⟨p+overhead,fun s k => ?_⟩
  obtain ⟨v,e⟩ := paired coin s k
  simp only [eval_add]
  constructor
  · intro r mem
    exact Nat.add_le_add (report_work v (h s k).1 r mem) (storage coin (AddressedCompactSourceInput.vertex s)
      (CompactBinarySolver.vertex s k) s k r mem)
  · intro r mem
    exact Nat.add_le_add (report_work e (h s k).2 r mem) (storage coin (AddressedCompactSourceInput.edge s)
      (CompactBinarySolver.edge s k) s k r mem)

end DirectedFlowCutGap.PhysicalPrefixChecked
