import Directed.MakeDraw
namespace Directed.Maker
open Finset Adaptive Fair Witness
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {b : ℚ} {w : Weights V} {z : Family V} {ρ B : ℝ}

structure Matches {X : Type} (c : Code X) (p : Law X) (d : ℕ) : Prop where
  ok : c.ok
  depth : c.depth ≤ d
  same : ∀ F, c.val F = p.mean F

theorem step_law (v : OK G P U (real z) b) (live : P.Nonempty)
    (pick : Update G ρ P U w B (real z) b)
    {q : ↥P → Finset V → Law (Finset V)} {r : ↥P → Finset V → Code (Finset V)} {d : ℕ}
    (hq : ∀ j Y, Run G ρ (P.erase j.val) (U \ Y) (real z) b (q j Y))
    (ep : ∀ j Y, Printed G ρ (P.erase j.val) (U \ Y) (real z) b (q j Y))
    (hm : ∀ j Y, Matches (r j Y) (q j Y) d) :
    ∃ p, Run G ρ P U w B p ∧ Printed G ρ P U w B p ∧
      Matches (draw G U z P live r) p (Fair.budget (Fintype.card V)+d) := by
  obtain ⟨ok,dep,t,cont,e⟩ := faithful v live r (fun j y => (hm j y).ok) (fun j y => (hm j y).depth)
  let R (i : t.law.I) := q i.1 (Adaptive.loss U (real z) (dist G (real z)) (t.law.out i))
  let m (F : Finset V → ℝ) (j : ↥P) := (t.cuts j).law.mean
    (fun x => (q j (hit U (real z j.val) (dist G (real z) j.val) x)).mean F)
  have law (F) : (P.card:ℝ)*(t.law.bind R).mean F = ∑ j : ↥P, m F j := by
    let f (x : Step V) := if h : x.1 ∈ P then
      (q ⟨x.1,h⟩ (Adaptive.loss U (real z) (dist G (real z)) x)).mean F else 0
    have eq : (t.law.bind R).mean F = t.law.mean f := by
      rw [Law.chain]
      unfold Law.mean
      apply sum_congr rfl
      intro i _
      have h := (t.drawn i).1
      unfold f
      rw [dite_eq_left h]
      rfl
    rw [eq,t.iter]
    apply sum_congr rfl
    intro j _
    unfold m f
    simp only [j.property,↓reduceDIte,Subtype.coe_eta]
    rfl
  refine ⟨t.law.bind R,.draw pick t R (fun i => hq i.1 _),.draw live pick q ep ?_,⟨ok,dep,?_⟩⟩
  · intro F
    exact ⟨m F,law F,fun j r er => cont j U r er (fun Y => (q j Y).mean F)⟩
  · intro F
    apply mul_left_cancel₀ (show (P.card:ℝ) ≠ 0 by exact_mod_cast (card_pos.mpr live).ne')
    rw [e,law]
    apply sum_congr rfl
    intro j _
    unfold m
    exact congrArg (t.cuts j).law.mean (funext (fun x => (hm j _).same F))
end Directed.Maker
