import Spanning.CloudMoves

namespace Spanning.Lower.Matching
open Finset
variable {V : Type} {s : ℕ} (M : Matching V s)

/-- Every Boolean cut of the projected multigraph is crossed unless constant. -/
def Solid : Prop :=
  ∀ f : V → Bool, (∀ p, f p.1 = f (M.mate p).1) → ∀ x y, f x = f y

theorem mate_inj : Function.Injective M.mate :=
  Function.LeftInverse.injective M.inv

theorem move_solid (solid : M.Solid) (π : Equiv.Perm (PortPair V s)) (ρ : Equiv.Perm V)
    (align : ∀ x, (π x).1 = ρ x.1) : (M.move π).Solid := by
  intro f h x y
  obtain ⟨u,rfl⟩ := ρ.surjective x
  obtain ⟨v,rfl⟩ := ρ.surjective y
  refine solid (f ∘ ρ) (fun p => ?_) u v
  have e := h (π p)
  rw [M.move_pair,align,align] at e
  exact e

variable [DecidableEq V] {a u : PortPair V s}

theorem witness (solid : M.Solid) (ne : a ≠ u)
    (bad : ¬ (M.swapReply a u).Solid) :
    ∃ f : V → Bool, f a.1 ≠ f (M.mate a).1 ∧ f a.1 = f u.1 ∧
      f (M.mate a).1 = f (M.mate u).1 ∧
      ∀ x, x ≠ a → x ≠ M.mate a → x ≠ u → x ≠ M.mate u →
        f x.1 = f (M.mate x).1 := by
  unfold Solid at bad
  push Not at bad
  obtain ⟨f,avoid,x,y,xy⟩ := bad
  have au := avoid a
  rw [M.swap_reply a u ne] at au
  have other := avoid (M.mate a)
  have swap := M.move_pair (Equiv.swap (M.mate a) u) u
  rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne
    (fun e => ne (M.mate_inj e.symm)) (M.ne u).symm] at swap
  rw [swapReply,swap] at other
  have rest (z : PortPair V s) (za : z ≠ a) (zt : z ≠ M.mate a)
      (zu : z ≠ u) (zv : z ≠ M.mate u) : f z.1 = f (M.mate z).1 := by
    have h := avoid z
    have v : M.mate z ≠ u := fun e => zv (by rw [← e,M.inv])
    rwa [M.swap_agree a u z zt zu (fun e => za (M.mate_inj e)) v] at h
  refine ⟨f,?_,au,other,rest⟩
  intro same
  apply xy
  apply solid f _ x y
  intro z
  by_cases za : z = a
  · rwa [za]
  by_cases zt : z = M.mate a
  · rw [zt,M.inv];exact same.symm
  by_cases zu : z = u
  · rw [zu,← au,← other,same]
  by_cases zv : z = M.mate u
  · rw [zv,M.inv,← au,← other,same]
  exact rest z za zt zu zv

theorem either_solid (solid : M.Solid) (ne : a ≠ u) (far : a ≠ M.mate u) :
    (M.swapReply a u).Solid ∨ (M.swapReply a (M.mate u)).Solid := by
  by_contra! k
  obtain ⟨f,d,au,tv,r⟩ := M.witness solid ne k.1
  obtain ⟨g,e,av,tu,q⟩ := M.witness solid far k.2
  rw [M.inv] at tu
  let c := fun x => decide (f x = g x)
  have eq (x y z w : Bool) (dx : x ≠ y) (dz : z ≠ w) :
      decide (x = z) = decide (y = w) := by
    revert x y z w;decide
  have first : c a.1 = c (M.mate a).1 := eq _ _ _ _ d e
  have second : c u.1 = c (M.mate u).1 := by
    unfold c
    rw [← au,← tv,← tu,← av]
    exact eq _ _ _ _ d e.symm
  have all := solid c (by
    intro z
    by_cases za : z = a
    · rwa [za]
    by_cases zt : z = M.mate a
    · rw [zt,M.inv];exact first.symm
    by_cases zu : z = u
    · rwa [zu]
    by_cases zv : z = M.mate u
    · rw [zv,M.inv];exact second.symm
    have h := q z za zt zv (by rwa [M.inv])
    simp only [c,r z za zt zu zv,h]) a.1 u.1
  unfold c at all
  rw [← au,← tu] at all
  have ex (x y z : Bool) (h : decide (x = y) = decide (x = z)) : y = z := by
    revert x y z;decide
  exact e (ex _ _ _ all)

end Spanning.Lower.Matching
