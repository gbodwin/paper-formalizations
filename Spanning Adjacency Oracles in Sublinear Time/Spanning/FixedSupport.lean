import Spanning.Fixed

namespace Spanning.Random
open Finset
variable {A : Type} {j w d : ℕ}

theorem ideal_pos {f : A → ℚ} (ok : ∀ x, 0 ≤ f x) (p : Program A) :
    0 ≤ Program.ideal f p := by
  induction p with
  | stop x => exact ok x
  | ask m _ next ih =>
    exact div_nonneg (sum_nonneg fun i _ => ih i) (Nat.cast_nonneg _)

theorem support {f : Option A → ℚ} (ok : ∀ x, 0 ≤ f x) (p : Code A)
    (low : Program.ideal f p ≤ 0) (a : Seed j w d) {y : A} (hit : fixed a p = some y) :
    f (some y) ≤ 0 := by
  induction p generalizing d with
  | stop x =>
    rw [fixed] at hit
    rw [← hit]
    exact low
  | ask m pos next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [fixed] at hit
      obtain ⟨i,eq,u⟩ := Option.bind_eq_some_iff.mp hit
      refine ih i ?_ (fun k : Fin d => a k.succ) u
      rw [Program.ideal,mean,div_le_iff₀ (show (0:ℚ) < m by exact_mod_cast pos),
        zero_mul] at low
      exact (single_le_sum (f := fun t => Program.ideal f (next t))
        (fun _ _ => ideal_pos ok _) (mem_range.mpr (chosen_lt eq))).trans low

open Classical in
theorem supported_by {X : Type} (S : Finset X) (g : X → A) (p : Code A)
    (law : ∀ f : Option A → ℚ, Program.ideal f p = (∑ x ∈ S, f (some (g x))) / (S.card:ℚ))
    (a : Seed j w d) {y : A} (hit : fixed a p = some y) :
    ∃ x ∈ S, y = g x := by
  let f := fun z : Option A => if ∃ x ∈ S, z = some (g x) then (0:ℚ) else 1
  have ok : ∀ z, 0 ≤ f z := by intro z; unfold f; split <;> norm_num
  have low : Program.ideal f p ≤ 0 := by
    rw [law,sum_eq_zero,zero_div]
    intro x hx
    exact ite_eq_left (show ∃ z ∈ S, some (g x) = some (g z) from ⟨x,hx,rfl⟩)
  have t := support ok p low a hit
  unfold f at t
  split at t
  · simpa using (by assumption : ∃ x ∈ S, some y = some (g x))
  · norm_num at t

end Spanning.Random
