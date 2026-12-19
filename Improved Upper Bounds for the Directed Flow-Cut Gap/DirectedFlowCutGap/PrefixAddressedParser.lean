import DirectedFlowCutGap.PrefixStateChecked
import DirectedFlowCutGap.AddressedCompactSourceInput

/-! Reuse the addressed source framer for the preliminary graph check.
Repricing the parser changes only work. The consumed tape, optional frame
and cost of storing the two control words are preserved together. -/
namespace DirectedFlowCutGap.PrefixAddressedParser
open BinaryArithmetic (Bits value)
open CompactPrefixLoop (Probe)
open PhysicalCoverAccess (Read)
open PrefixStateLoop (Trace run)
open PrefixStateChecked (checked charged)
open CompactFairWord (coin)
open AddressedCompactSourceInput (validationPolynomial validationBudget validationPolynomial_eval)
open Polynomial

def observe (t : Trace) := (t.report.tape,t.report.frame,t.storage)

variable {M : Type → Type} [Monad M]

def vertex (bit : M Bool) (s k : Bits) :=
  checked bit (AddressedCompactSourceInput.vertex s) (CompactBinarySolver.vertex s k) s k

def edge (bit : M Bool) (s k : Bits) :=
  checked bit (AddressedCompactSourceInput.edge s) (CompactBinarySolver.edge s k) s k

private theorem same [LawfulMonad M] {A : Type} (bit : M Bool) (p q : Read A)
    (eq : p.1 = q.1) (probe : Probe) (s k : Bits) :
    (observe <$> checked bit p probe s k) = (observe <$> checked bit q probe s k) := by
  cases h : q.1 with
  | none => simp only [checked,eq,h,map_pure]; rfl
  | some a => simp only [checked,eq,h,Functor.map_map]; rfl

theorem paired [LawfulMonad M] (bit : M Bool) (s k : Bits) :
    (observe <$> vertex bit s k) = (observe <$> PrefixStateChecked.vertex bit s k) ∧
    (observe <$> edge bit s k) = (observe <$> PrefixStateChecked.edge bit s k) :=
  ⟨same bit _ _ ((AddressedCompactSourceInput.vertex_value s).trans
      (ChargedSourceAssembly.vertex_value s).symm) _ _ _,
    same bit _ _ ((AddressedCompactSourceInput.edge_value s).trans
      (ChargedSourceAssembly.edge_value s).symm) _ _ _⟩

private theorem replace {A : Type} (p q : Read A) (eq : p.1 = q.1)
    (probe : Probe) (s k : Bits) (r : Trace)
    (mem : r ∈ (checked coin p probe s k).support) :
    ∃ t ∈ (checked coin q probe s k).support,
      observe r = observe t ∧ r.report.work + q.2 = t.report.work + p.2 := by
  cases h : q.1 with
  | none =>
    simp only [checked,eq,h] at mem ⊢
    change r ∈ (PMF.pure _).support at mem
    rw [PMF.support_pure,Set.mem_singleton_iff] at mem
    subst r
    refine ⟨⟨⟨[],none,q.2+4⟩,4⟩,?_,rfl,?_⟩
    · change _ ∈ (PMF.pure _).support
      rw [PMF.support_pure,Set.mem_singleton_iff]
    dsimp only
    omega
  | some a =>
    simp only [checked,eq,h] at mem ⊢
    change r ∈ ((run coin probe s k).map _).support at mem
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
    refine ⟨charged t q.2,?_,rfl,?_⟩
    · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨t,ht,rfl⟩
    · simp only [charged,CompactCheckedPrefix.addFee]
      omega

private theorem transfer {A : Type} (p q : Read A) (eq : p.1 = q.1)
    (probe : Probe) (s k : Bits) (f : Polynomial ℕ) (cost : p.2 ≤ validationBudget s.length)
    (bound : ∀ t ∈ (checked coin q probe s k).support,
      t.report.work+t.storage ≤ f.eval (s.length+k.length+value k))
    (r : Trace) (mem : r ∈ (checked coin p probe s k).support) :
    r.report.work+r.storage ≤ (f+validationPolynomial).eval (s.length+k.length+value k) := by
  obtain ⟨t,ht,obs,work⟩ := replace p q eq probe s k r mem
  have fee := bound t ht
  have sameStorage : r.storage = t.storage := congrArg (fun z => z.2.2) obs
  rw [← validationPolynomial_eval] at cost
  have paid := cost.trans (PhysicalIntegerRoundingCost.eval_mono validationPolynomial
    (show s.length ≤ s.length+k.length+value k by omega))
  rw [eval_add]
  omega

theorem all_inputs : ∃ p : Polynomial ℕ, ∀ s k : Bits,
    (∀ r ∈ (vertex coin s k).support, r.report.work + r.storage ≤ p.eval (s.length+k.length+value k)) ∧
    (∀ r ∈ (edge coin s k).support, r.report.work + r.storage ≤ p.eval (s.length+k.length+value k)) := by
  obtain ⟨p,h⟩ := PrefixStateChecked.all_inputs
  refine ⟨p+validationPolynomial,fun s k => ?_⟩
  exact ⟨transfer _ _ ((AddressedCompactSourceInput.vertex_value s).trans
      (ChargedSourceAssembly.vertex_value s).symm) _ s k p (AddressedCompactSourceInput.vertex_paid s)
      (h s k).1,
    transfer _ _ ((AddressedCompactSourceInput.edge_value s).trans
      (ChargedSourceAssembly.edge_value s).symm) _ s k p (AddressedCompactSourceInput.edge_paid s)
      (h s k).2⟩

end DirectedFlowCutGap.PrefixAddressedParser
