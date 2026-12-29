import Directed.PolyStrong
namespace Directed.Poly
open Finset Height Maker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [LinearOrder J]
    {A : I → J → ℚ} {b : I → ℚ} {d x : J → ℚ} {y : I → ℚ} {m : ℕ}

theorem first (hx : LP.Primal A b x) (hy : LP.Dual A d y)
    (ha : ∀ i j, UnitEntry (A i j)) (hb : ∀ i, Small m (b i)) (hd : ∀ j, Small m (d j)) :
    Nat.find (terminates hx hy) ≤ 2^radius (Fintype.card J+1) m := by
  obtain ⟨u,v,p,q,eq,a,c,_⟩ := small_strong hx hy ha hb hd
  apply Nat.find_min'
  exact ⟨u,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr a.grid,p,
    mem_image.mpr ⟨v,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr c.grid,q⟩,eq.symm⟩⟩⟩

theorem stop_bound (x : J → ℚ) (y : I → ℚ)
    (ha : ∀ i j, UnitEntry (A i j)) (hb : ∀ i, Small m (b i)) (hd : ∀ j, Small m (d j)) :
    Height.stop A b d x y ≤ 2^radius (Fintype.card J+1) m := by
  unfold Height.stop
  split
  next e => exact first e.1 e.2 ha hb hd
  exact Nat.zero_le _

theorem solved (hx : LP.Primal A b x) (hy : LP.Dual A d y)
    (ha : ∀ i j, UnitEntry (A i j)) (hb : ∀ i, Small m (b i)) (hd : ∀ j, Small m (d j)) :
    let n := Fintype.card J
    let e := radius (n+1) m
    let z := Maker.solve A b d x y
    LP.Primal A b z ∧ (∀ j, Small (e+1) (z j)) ∧
      ∃ v, LP.Dual A d v ∧ dot d z = dot b v ∧ Compact e v ∧ (supp v).card ≤ n := by
  intro n e z
  obtain ⟨p,v,q,eq⟩ := Maker.solve_spec hx hy
  obtain ⟨u,w,h,g,a,_,c,size⟩ := small_strong hx hy ha hb hd
  refine ⟨p,?_,w,g,le_antisymm (LP.weak p g) ?_,c,size⟩
  · intro j
    unfold z Maker.solve
    rw [dite_eq_left (And.intro hx hy)]
    have mem := (mem_filter.mp (selected _ (Nat.find_spec (terminates hx hy)))).1
    exact grid_small (Fintype.mem_piFinset.mp mem j) (first hx hy ha hb hd)
  change dot d z = dot b v at eq
  rw [← a,eq]
  exact LP.weak h q
end Directed.Poly
