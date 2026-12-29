import Directed.FairLevels
noncomputable section
namespace Directed.Fair
open Finset Adaptive Witness
variable {V : Type} [Fintype V] [LinearOrder V]
    {G : V → V → Prop} [DecidableRel G] {w : Weights V}
    {U : Finset V} {P : Finset (Pair V)} {B : ℝ}

def budget (n : ℕ) := n^2+(2*n+3)

omit [LinearOrder V] in
theorem card_bound (P : Finset (Pair V)) : P.card ≤ (Fintype.card V)^2 := by
  simpa [Pair,sq] using card_le_univ P

theorem trial (v : OK G P U w B) (rw' : ∀ j ∈ P, ∀ x, RatVal (w j x)) (live : P.Nonempty) :
    ∃ t : Trial P w (dist G w), (∀ j, ContinuousLevel (t.cuts j)) ∧
      Implements t.law (budget (Fintype.card V)) := by
  have e (j : ↥P) : ∀ x, RatVal (dist G w j.val x) := by
    intro x
    unfold dist
    rcases Program.metric_spec G (v.nn j) j.val.1 x with e|⟨S,_,e⟩
    · rw [e]; exact rat_one
    · rw [e]; exact rat_sum S (fun y _ => rw' _ j.property y)
  choose c hc hq hd using fun j : ↥P =>
    level (v.nn j) (Program.metric_label (v.nn j) (v.far j)) (rw' _ j.property) (e j)
  let t : Trial P w (dist G w) := ⟨live,c⟩
  refine ⟨t,hc,?_⟩
  have : Nonempty ↥P := nonempty_coe_sort.mpr live
  let s := Law.uniform ↥P
  have hd' : Implements s (Fintype.card V^2) := by
    refine compile _ (fun i => ⟨(Fintype.card ↥P:ℚ)⁻¹,?_⟩) ?_
    · change _ = (Fintype.card ↥P:ℝ)⁻¹; simp
    · change Fintype.card ↥P ≤ _
      rw [Fintype.card_coe]; exact card_bound P
  have ht := hd'.chain (q:=fun j => (c j).law) (fun i => compile _ (hq i) (hd i))
  obtain ⟨a,ha,da,ea⟩ := ht
  refine ⟨a,ha,da,?_⟩
  intro f
  refine (ea f).trans ?_
  change (∑ i : Σ j : ↥P, (c j).law.I,
    (Fintype.card ↥P:ℝ)⁻¹*(c i.1).law.wt i.2*f i) =
    ∑ i : Σ j : ↥P, (c j).law.I, (P.card:ℝ)⁻¹*(c i.1).law.wt i.2*f i
  rw [Fintype.card_coe]
end Directed.Fair
