import Systems
import Perturb
noncomputable section
set_option autoImplicit false
namespace BBW.Extra
open Ties
variable {V : Type} [Fintype V] {E : V → V → Prop} {g : Weight V}

/-- Definition 1.2 always permits selecting just one path per reachable pair,
including on asymmetric supports. No aspect bound for this selection. -/
theorem tieSelection (pg : Positive E g) :
    ∃ h, Positive E h ∧ Preserves E g h ∧ (rev g = g → rev h = h) ∧
      ∀ ⦃x y⦄ (p q : Path E x y), Shortest h p → Shortest h q → p = q := by
  obtain ⟨d,pd,sd,_,_,_,sep⟩ :=
    perturb (E := E) (g := fun _ _ => 1) (fun _ _ _ => zero_lt_one) rfl
  obtain ⟨s,ps,ref⟩ := choose_step E g d
  refine ⟨adjust g d s,fun _ _ e => add_pos (pg e) (mul_pos ps (pd e)),?_,?_,?_⟩
  · intro x y p sh q
    exact le_of_not_gt (fun l => (ref q p l).not_ge (sh q))
  · intro eq
    funext x y
    have e : g y x = g x y := congrFun (congrFun eq x) y
    have l : d y x = d x y := congrFun (congrFun sd x) y
    simp only [rev,adjust,e,l]
  · intro x y p q hp hq
    have eq := (hp q).antisymm (hq p)
    have old : p.val.cost g = q.val.cost g := by
      by_contra ne
      exact ref.protect p q ne eq
    rw [adjusted,adjusted,old] at eq
    exact sep p q (mul_left_cancel₀ ps.ne' (add_left_cancel eq))

omit [Fintype V] in
/-- Precise complementary formulation for fixed support and budget. -/
theorem complement (B : ℝ) :
    (¬ ∀ g : Weight V, Positive E g →
        ∃ h t, Aspect E h t ∧ t ≤ B ∧ Preserves E g h) ↔
     ∃ g : Weight V, Positive E g ∧
       ∀ h t, Aspect E h t → t ≤ B → ¬ Includes E E h g := by
  simp only [subsystem]
  push Not
  rfl
end BBW.Extra
