import Weak.Scale
noncomputable section
namespace Directed.Grid
open Finset Adaptive Maker
open scoped Classical
attribute [local instance] eqNodes

section
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {w : Weights V} {ρ B : ℝ} {p : Law (Finset V)}

/-- Complete continuation with unchanged weights and exactly k iterations. -/
inductive Same (G : V → V → Prop) [Fintype V] [LinearOrder V] [DecidableRel G]
    (ρ : ℝ) (w : Weights V) (B : ℝ) : Finset (Pair V) → Finset V → ℕ → Finset V → Prop where
  | done {U : _} : Same G ρ w B ∅ U 0 U
  | more {P U k Z : _} (u : Update G ρ P U w B w B)
      (t : Trial P w (dist G w)) (i : t.law.I)
      (tailRun : Same G ρ w B (tail P (t.law.out i))
        (rem U w (dist G w) (t.law.out i)) k Z) : Same G ρ w B P U (k+1) Z

theorem allStay (r : Run G ρ P U w B p) (h : OK G P U w B) (pos : 0 < ρ)
    (zero : W P U w = 0) : ∀ i : p.I, Same G ρ w B P U P.card (p.out i) := by
  induction r with
  | done => exact fun _ => .done
  | @draw P U w B z b update t q _ ih =>
    cases update with
    | adopt y lt => exact (lt.not_ge (zero.trans_le (mul_nonneg pos.le (W_nn y.valid)))).elim
    | stay m e =>
      intro i
      let x := t.law.out i.1
      have v : OK G (tail P x) (rem U w (dist G w) x) w B := h.shrink (erase_subset ..) sdiff_subset
      have z : W (tail P x) (rem U w (dist G w) x) w = 0 :=
        le_antisymm ((W_mono h (erase_subset ..) sdiff_subset).trans_eq zero) (W_nn v)
      have l : P.card = (tail P x).card + 1 := by
        rw [tail,card_erase_of_mem (t.drawn i.1).1]
        have := card_pos.mpr t.live
        omega
      rw [l]
      exact .more (.stay m e) t i.1 (ih i.1 v z i.2)
end

variable {L : ℕ} [NeZero L]
def failure (z : Step (Node L) × Step (Node L)) :=
  z.1.1 = idle L ∧ trigger z.2

def two (t : Trial (pairs L) opt (dist arc opt)) (u : Trial (rest L) opt (dist arc opt)) :=
  t.law.mean fun x => u.law.mean fun y => if failure (x,y) then 1 else 0

omit [NeZero L] in
theorem joint (t : Trial (pairs L) opt (dist arc opt)) (u : Trial (rest L) opt (dist arc opt)) :
    two t u = t.law.prob (fun x => x.1 = idle L) * u.law.prob trigger := by
  rw [two,Law.prob,mul_comm _ (u.law.prob trigger),← t.law.mul]
  apply congrArg t.law.mean
  funext x
  by_cases hx : x.1 = idle L
  · simp [failure,hx,Law.prob]
  simp [failure,hx]

/-- A legal two-draw prefix of Algorithm 2. The second trial is used only
on the idle branch. Elsewhere the ordinary run-existence theorem applies. -/
theorem lemma15_obstruction (h : 32 ≤ L) :
    let ρ := logTwo (n L)
    let P := rest L
    Update arc ρ (pairs L) univ (w0 L) (1/L) opt (4*(1/L)) ∧
    Update arc ρ P univ opt (4*(1/L)) opt (4*(1/L)) ∧
    (n L:ℝ) * ((P.card:ℝ)^2 * (n L:ℝ)^3) <
      (P.card:ℝ)^2 * W P univ opt ^ 2 * (L:ℝ)^3 ∧
    ∃ (t : Trial (pairs L) opt (dist arc opt)) (u : Trial P opt (dist arc opt)),
      1 ≤ (n L:ℝ)^5 * two t u ∧
      ∀ x y, failure (x,y) → y.1 ∈ P →
        tail (pairs L) x = P ∧ next x = univ ∧
        W (tail P y) (next y) opt = 0 ∧
        (∃ p, Run arc ρ (tail P y) (next y) opt (4*(1/L)) p) ∧
        ∀ p, Run arc ρ (tail P y) (next y) opt (4*(1/L)) p →
          ∀ i : p.I, Same arc ρ opt (4*(1/L)) (tail P y) (next y) (P.card-1) (p.out i) := by
  intro ρ P
  obtain ⟨a,b⟩ := logs h
  have pos : 0 < ρ := zero_lt_one.trans_le a
  have m := optimal (Subset.refl (pairs L))
  obtain ⟨k,d,s⟩ := remains (L:=L)
  obtain ⟨t⟩ := Trial.exists_trial m.valid ⟨_,imem⟩
  obtain ⟨u⟩ := Trial.exists_trial (optimal s).valid ⟨_,k⟩
  refine ⟨.adopt m (switch hmem pos b),stay a,duration_gap h d,t,u,?_,?_⟩
  · rw [joint]
    exact prob_gap h _ _ (firstOdds t) (odds k u)
  intro x y e hy
  have v : OK arc (tail P y) (next y) opt (4*(1/L)) :=
    (optimal s).valid.shrink (erase_subset ..) sdiff_subset
  refine ⟨(nextIdle e.1).1,(nextIdle e.1).2,collapse e.2,
    run_exists ρ v (by positivity),fun p r => ?_⟩
  have q := allStay r v pos (collapse e.2)
  rwa [show (tail P y).card = P.card-1 from card_erase_of_mem hy] at q
end Directed.Grid
