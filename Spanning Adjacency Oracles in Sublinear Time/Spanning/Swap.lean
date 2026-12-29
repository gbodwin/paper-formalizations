import Spanning.Reject
import Mathlib.Logic.Equiv.Basic

namespace Spanning.Random
open Finset Sampling.Machine
variable {b m j : ℕ} {x y : Block b}

theorem swap_valid (hx : x ∈ valid b m) (hy : y ∈ valid b m) (a : Block b) :
    number b (Equiv.swap x y a) < m ↔ number b a < m := by
  have h := (mem_filter.mp hx).2
  have g := (mem_filter.mp hy).2
  by_cases ex : a = x
  · rw [ex,Equiv.swap_apply_left]
    exact iff_of_true g h
  by_cases ey : a = y
  · rw [ey,Equiv.swap_apply_right]
    exact iff_of_true h g
  rw [Equiv.swap_apply_of_ne_of_ne ex ey]

theorem select_swap (hx : x ∈ valid b m) (hy : y ∈ valid b m) (w : Fin j → Block b) :
    select m (fun i => Equiv.swap x y (w i)) = (select m w).map (Equiv.swap x y) := by
  have eq : (fun i => decide (number b (Equiv.swap x y (w i)) < m)) =
      (fun i => decide (number b (w i) < m)) := by
    funext i
    exact Bool.eq_iff_iff.mpr (by simpa using swap_valid hx hy (w i))
  unfold select
  rw [eq,Option.map_map]
  rfl

def out (m j : ℕ) (x : Block b) :=
  (univ : Finset (Fin j → Block b)).filter fun w => select m w = some x

theorem out_card (hx : x ∈ valid b m) (hy : y ∈ valid b m) (j : ℕ) :
    (out m j x).card = (out m j y).card := by
  let f := fun (w : Fin j → Block b) i => Equiv.swap x y (w i)
  have inv : ∀ w, f (f w) = w := by intro w; funext i; simp [f]
  apply card_bij' (fun w _ => f w) (fun w _ => f w)
  · intro w h
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [show f w = (fun i => Equiv.swap x y (w i)) from rfl,select_swap hx hy,(mem_filter.mp h).2,
      Option.map_some,Equiv.swap_apply_left]⟩
  · intro w h
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [show f w = (fun i => Equiv.swap x y (w i)) from rfl,select_swap hx hy,(mem_filter.mp h).2,
      Option.map_some,Equiv.swap_apply_right]⟩
  · exact fun w _ => inv w
  · exact fun w _ => inv w

end Spanning.Random
