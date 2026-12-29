import Spanning.SolidSwap
import Spanning.PairSides
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Spanning.Lower.Exposure.Connected
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {s h k : ℕ}

theorem orbit (f : Fin h → Bool) (step : ∀ i, f i = f (finRotate h i)) (i j : Fin h) :
    f i = f j := by
  let _ := i.neZero
  have reach (m : ℕ) : f i = f ((finRotate h)^[m] i) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (step _)
  have t := reach (j-i).val
  rw [← finCycle_eq_finRotate_iterate,finCycle_apply,add_sub_cancel] at t
  exact t

omit [DecidableEq V] in
theorem split_vertices (sz : Fintype.card V = 2*h) {x y : V} (d : x ≠ y) :
    ∃ e : V ≃ Bool × Fin h, (e x).1 ≠ (e y).1 := by
  let e : V ≃ Bool × Fin h := Fintype.equivOfCardEq (by simp [sz])
  by_cases ne : (e x).1 ≠ (e y).1
  · exact ⟨e,ne⟩
  let u := (!(e x).1,(e x).2)
  have v : e x ≠ u := by
    intro eq
    have t := congrArg Prod.fst eq
    simp [u] at t
  refine ⟨e.trans (Equiv.swap (e y) u),?_⟩
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (fun z => d (e.injective z)) v]
  simp [u]

def spin (e : V ≃ Bool × Fin h) : Equiv.Perm V :=
  (e.trans (Equiv.prodCongr (Equiv.refl _) (finRotate h))).trans e.symm

omit [Fintype V] [DecidableEq V] in
theorem spin_step (e : V ≃ Bool × Fin h) (x : V) :
    e (spin e x) = ((e x).1,finRotate h (e x).2) := by
  unfold spin
  rw [Equiv.trans_apply,e.apply_symm_apply]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem equal_on_half (e : V ≃ Bool × Fin h) (f : V → Bool) (step : ∀ x, f x = f (spin e x))
    {x y : V} (same : (e x).1 = (e y).1) : f x = f y := by
  let g := fun i => f (e.symm ((e y).1,i))
  have a : ∀ i, g i = g (finRotate h i) := by
    intro i
    simpa [g,spin] using step (e.symm ((e y).1,i))
  have t := orbit g a (e x).2 (e y).2
  unfold g at t
  rw [Prod.eta,e.symm_apply_apply,← same,Prod.eta,e.symm_apply_apply] at t
  exact t

abbrev Code (k : ℕ) := Option (Bool × Fin k)

theorem code_at (size : s*s = 2*k+1) (x : Fin s × Fin s) :
    ∃ e : Fin s × Fin s ≃ Code k, e x = none := by
  let e : Fin s × Fin s ≃ Code k := Fintype.equivOfCardEq (by simp [Code,size])
  exact ⟨e.trans (Equiv.swap (e x) none),Equiv.swap_apply_left ..⟩

def cycleMap (π : Equiv.Perm V) (f : V → V) : V × Code k → V × Code k
| (v,none) => (f v,none)
| (v,some (false,t)) => (π v,some (true,t))
| (v,some (true,t)) => (π.symm v,some (false,t))

def coding (E : V → (Fin s × Fin s ≃ Code k)) : PortPair V s ≃ V × Code k where
  toFun t := (t.1,E t.1 t.2)
  invFun t := (t.1,(E t.1).symm t.2)
  left_inv := by intro t;simp
  right_inv := by intro t;simp

def cyclic (π : Equiv.Perm V) (f : V → V) (inv : ∀ x, f (f x) = x)
    (ne : ∀ x, x ≠ f x) (E : V → (Fin s × Fin s ≃ Code k)) : Matching V s where
  mate t := (coding E).symm (cycleMap π f (coding E t))
  inv t := by
    apply (coding E).injective
    simp only [Equiv.apply_symm_apply]
    generalize coding E t = z
    rcases z with ⟨v,_|⟨_|_,u⟩⟩ <;> simp [cycleMap,inv]
  ne t := by
    intro h
    have m := congrArg (coding E) h
    rw [Equiv.apply_symm_apply] at m
    generalize coding E t = z at m
    rcases z with ⟨v,_|⟨_|_,u⟩⟩ <;> simp [cycleMap,ne] at m

end Spanning.Lower.Exposure.Connected
