import Directed.Stopped
import Directed.TieGuarantee
namespace Directed.Ties
open Finset Adaptive Fair Maker
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

open Witness
abbrev Continue (V : Type) := Log V → Finset (Pair V) → Finset V → Bool

def prefixCode (w : Family V) (keep : Continue V) :
    ℕ → Log V → Finset (Pair V) → Finset V → Code (Finset V)
  | 0,_,_,U => .emit U
  | k+1,h,P,U =>
    if live : P.Nonempty then
      if keep h P U then
        Maker.draw G U w P live (fun j Y => prefixCode w keep k ((j.val,Y)::h) (P.erase j.val) (U \ Y))
      else .emit ∅
    else .emit ∅

open scoped Classical
noncomputable def alive (a b : V) (U : Finset V) : ℝ :=
  if Live G U a b then 1 else 0

theorem halt (a b : V) (w : Family V) (k : ℕ) :
    Prefix G (real w) a b P U (k+1) (alive G a b ∅) := by
  rw [alive,ite_eq_right (by simp [Live])]
  exact .halt

variable (keep : Continue V) (a b : V)
theorem joint (v : OK G P U (real w) B) (k : ℕ) :
    let c := prefixCode G w keep k log P U
    c.ok ∧ c.depth ≤ k*Fair.budget (Fintype.card V) ∧
    Prefix G (real w) a b P U k (c.val (alive G a b)) := by
  induction k generalizing P U log with
  | zero => exact ⟨trivial,Nat.zero_le _,.last⟩
  | succ k ih =>
    rw [prefixCode]
    split
    · rename_i live
      split
      · let r := fun (j : ↥P) (Y : Finset V) =>
          prefixCode G w keep k ((j.val,Y)::log) (P.erase j.val) (U \ Y)
        have recs (j : ↥P) (Y : Finset V) :=
          ih ((j.val,Y)::log) (v.shrink (erase_subset j.val P) (sdiff_subset (t:=Y)))
        obtain ⟨ok,dep,t,_,law⟩ := faithful v live r (fun j y => (recs j y).1) (fun j y => (recs j y).2.1)
        rw [Nat.succ_mul,add_comm]
        refine ⟨ok,dep,?_⟩
        let f := fun x : Step V => if h : x.1 ∈ P then
          (r ⟨x.1,h⟩ (Adaptive.loss U (real w) (dist G (real w)) x)).val (alive G a b) else 0
        have eq : (Maker.draw G U w P live r).val (alive G a b) = t.law.mean f := by
          apply mul_left_cancel₀ (show (P.card:ℝ) ≠ 0 by exact_mod_cast (card_pos.mpr live).ne')
          rw [law,t.iter]
          apply sum_congr rfl
          intro j _
          simp only [f,j.property,↓reduceDIte,Subtype.coe_eta]
          rfl
        change Prefix G (real w) a b P U (k+1) ((Maker.draw G U w P live r).val (alive G a b))
        rw [eq]
        apply Prefix.next t (fun i => f (t.law.out i))
        intro i
        rw [show f (t.law.out i) = _ from dite_eq_left (t.drawn i).1]
        exact (recs i.1 _).2.2
      exact ⟨trivial,Nat.zero_le _,halt G a b w k⟩
    exact ⟨trivial,Nat.zero_le _,halt G a b w k⟩
end Directed.Ties
