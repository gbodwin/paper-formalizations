import Directed.FairTrial
noncomputable section
namespace Directed.Fair
open Finset Adaptive Witness
variable {V : Type} [Fintype V] [LinearOrder V]
    {G : V → V → Prop} [DecidableRel G] {w : Weights V}
    {U : Finset V} {P : Finset (Pair V)} {B : ℝ}

/-- Backward integral semantics. The minimizer is fixed before the current
draw, then the future may use the demand and the entire observed cut. -/
inductive Printed (G : V → V → Prop) [DecidableRel G] (ρ : ℝ) :
    Finset (Pair V) → Finset V → Weights V → ℝ → Law (Finset V) → Prop where
  | done {U w B : _} : Printed G ρ ∅ U w B (.pure U)
  | draw {P U w B z b p : _} (live : P.Nonempty) (pick : Update G ρ P U w B z b)
      (q : ↥P → Finset V → Law (Finset V))
      (rest : ∀ j Y, Printed G ρ (P.erase j.val) (U \ Y) z b (q j Y))
      (kernel : ∀ F : Finset V → ℝ, ∃ e : ↥P → ℝ, (P.card:ℝ)*p.mean F = ∑ j, e j ∧
        ∀ j r, (∀ x, dist G z j.val x = min 1 (r x)) →
          Integral (fun t => (q j (closed U (z j.val) r t)).mean F) 0 1 (e j)) :
      Printed G ρ P U w B p

theorem realize (ρ : ℝ) (v : OK G P U w B) (hb : 0 ≤ B)
    (hw : ∀ j ∈ P, ∀ x, RatVal (w j x)) (hbq : RatVal B) :
    ∃ p, Run G ρ P U w B p ∧ Printed G ρ P U w B p ∧
        Implements p (P.card*budget (Fintype.card V)) := by
  induction P using Finset.strongInductionOn generalizing U w B with
  | _ P ih =>
    by_cases hp : P = ∅
    · subst P
      exact ⟨_,.done,.done,(atom U).weaken (Nat.zero_le _)⟩
    have live := nonempty_iff_ne_empty.mpr hp
    obtain ⟨y,ry,m⟩ := rational_min v hb hw hbq
    have hs : ∃ z b, Update G ρ P U w B z b ∧ (∀ j ∈ P, ∀ x, RatVal (z j x)) ∧ RatVal b := by
      rcases le_or_gt (W P U w) (ρ * W P U y) with h | h
      · exact ⟨_,_,.stay m h,hw,hbq⟩
      · exact ⟨_,_,.adopt m h,ry,(show RatVal 4 from ⟨4,by norm_num⟩).mul hbq⟩
    obtain ⟨z,b,pick,rz,rb⟩ := hs
    obtain ⟨vz,b0⟩ := pick.valid v hb
    obtain ⟨t,cont,sample⟩ := trial vz rz live
    choose q hq ep bits using fun (j : ↥P) (Y : Finset V) =>
      ih (P.erase j.val) (erase_ssubset j.property)
        (vz.shrink (erase_subset ..) (sdiff_subset (t:=Y))) b0
        (fun i hi => rz _ (erase_subset _ _ hi)) rb
    let R (i : t.law.I) := q i.1 (loss U z (dist G z) (t.law.out i))
    refine ⟨t.law.bind R,.draw pick t R (fun i => hq i.1 _),.draw live pick q ep ?_,?_⟩
    · intro F
      let f (x : Step V) := if h : x.1 ∈ P then
        (q ⟨x.1,h⟩ (loss U z (dist G z) x)).mean F else 0
      have eq : (t.law.bind R).mean F = t.law.mean f := by
        rw [Law.chain]
        unfold Law.mean
        apply sum_congr rfl
        intro i _
        have h := (t.drawn i).1
        unfold f
        rw [dite_eq_left h]
        rfl
      refine ⟨fun j => (t.cuts j).law.mean (fun u => f (j.val,u)),?_,?_⟩
      · rw [eq,t.iter]
      intro j r er
      have e : (fun u => f (j.val,u)) =
          (fun u => (q j (hit U (z j.val) (dist G z j.val) u)).mean F) := by
        funext u
        simp only [f,j.property,↓reduceDIte,Subtype.coe_eta]
        rfl
      dsimp only
      rw [e]
      exact cont j U r er (fun Y => (q j Y).mean F)
    · refine (sample.chain (q:=R) (e:=(P.card-1)*budget (Fintype.card V)) ?_).weaken ?_
      · intro i
        refine (bits i.1 _).weaken ?_
        rw [card_erase_of_mem i.1.property]
      · have he : P.card-1+1=P.card := Nat.sub_add_cancel (card_pos.mpr live)
        rw [add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,he]
end Directed.Fair
