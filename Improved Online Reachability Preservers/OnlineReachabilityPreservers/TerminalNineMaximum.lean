import OnlineReachabilityPreservers.TerminalNineCases

/-! An equivalent remaining question for the distinct nonempty reading
of Lemma 23 at nine in the small path range. The benchmark is H. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Comparison RowBand
variable {n p r C H : ℕ} {rows : Family n p}

def Hard (rows : Family n p) (r : ℕ) : Prop :=
  ∀ part : Family n p, (∀ i, (part i).Sublist (rows i)) → mass rows ≤ r * mass part →
    r * mass (light part) < mass part

def Output (n p H C : ℕ) : Prop :=
  ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 9 out ∧
    H ≤ C * mass out ∧ mass out ≤ H ∧ listOutputAverageCaps out

theorem Output.weaken {D : ℕ} (h : Output n p H C) (le : C ≤ D) : Output n p H D := by
  obtain ⟨v,hv,l,hl,out,ok,lo,hi,caps⟩ := h
  exact ⟨v,hv,l,hl,out,ok,lo.trans (Nat.mul_le_mul_right _ le),hi,caps⟩

theorem easy (valid : LiteralHalf 9 rows) (hn : 0 < n) (hp : 0 < p)
    (hr : 0 < r) (few : p^3 ≤ n^2) (dense : n ≤ mass rows) (h : ¬ Hard rows r) :
    Output n p (mass rows) (18 * (r * TerminalNine.loss r)) := by
  classical
  unfold Hard at h
  push Not at h
  obtain ⟨part,sub,big,share⟩ := h
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=r * TerminalNine.loss r) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => sublists (fun i => (valid.2.1 i).2) valid.2.2 hn hp hr few
        (hn.trans_le dense) sub big share)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

def Claim (C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → p^3 ≤ n^2 →
    ∃ H, HalfMaximum n p 9 H ∧ Output n p H C

def Restricted (r C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → p^3 ≤ n^2 →
    ∀ rows : Family n p, LiteralHalf 9 rows → HalfMaximum n p 9 (mass rows) →
    Hard rows r → Output n p (mass rows) C

theorem criterion (hr : 0 < r) :
    (∃ C, Claim C) ↔ ∃ C, TerminalNine.Restricted r C := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro n p hn hp few rows ok top _
    obtain ⟨H,maximal,output⟩ := h hn hp few
    obtain ⟨w,good,eq⟩ := maximal.1
    have same : mass rows = H :=
      le_antisymm (maximal.2 rows ok) (eq ▸ top.2 w good)
    exact same.symm ▸ output
  rintro ⟨C,h⟩
  refine ⟨max C (18 * (r * TerminalNine.loss r)),?_⟩
  intro n p hn hp few
  obtain ⟨H,top,dense,_⟩ := half_exists (k:=9) hp (NarrowBudget.feasible few)
  refine ⟨H,top,?_⟩
  obtain ⟨rows,valid,eq⟩ := top.1
  subst H
  by_cases hard : Hard rows r
  · exact (h hn hp few rows valid top hard).weaken (le_max_left ..)
  exact (easy valid hn hp hr few dense hard).weaken (le_max_right ..)

end OnlineReachabilityPreservers.TerminalNine
