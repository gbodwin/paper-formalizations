import ShortcutComm.Grid
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Strict convexity of the integer paraboloid. Along a step in direction
v the affine functional supporting direction w increases by ‖v−w‖².
The functional is constant along a path of its own direction. -/

namespace ShortcutComm.Grid
open Finset
noncomputable section
variable {d L r n : ℕ}

def height (w : Directions d r) (b : Raw d) : ℤ :=
  (b.2.2 : ℤ) + b.1 * (norm w : ℤ) - 2 * ∑ j, ((w j).val : ℤ) * (b.2.1 j : ℤ)

def delta (w v : Directions d r) : ℤ :=
  ∑ j, ((v j).val - ((w j).val : ℤ))^2

theorem delta_nn (w v : Directions d r) : 0 ≤ delta w v :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem delta_zero (w : Directions d r) : delta w w = 0 := by simp [delta]

theorem delta_strict {w v : Directions d r} (hne : w ≠ v) : 0 < delta w v := by
  have he : ∃ j, w j ≠ v j := by
    by_contra! h; exact hne (funext h)
  obtain ⟨j,hj⟩ := he
  have h1 : (v j).val ≠ (w j).val := fun h => hj (Fin.ext h.symm)
  have h2 : (v j).val - ((w j).val : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero h2)
    (single_le_sum (f := fun i => ((v i).val - ((w i).val : ℤ))^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))

theorem delta_formula (w v : Directions d r) :
    delta w v = norm v + (norm w : ℤ) - 2 * ∑ j, ((w j).val : ℤ) * (v j).val := by
  unfold delta norm
  push_cast
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl (by intro j _; ring)

theorem line_height (w : Directions d r) (a : Id d L r) (i : ℕ) :
    height w (line a i) = height w (line a 0) + i * delta w a.2 := by
  have he : (∑ j, ((w j).val : ℤ) * ((a.1.1 j).val + (i : ℤ) * (a.2 j).val)) =
      ∑ j, ((w j).val : ℤ) * (a.1.1 j).val +
      (i : ℤ) * ∑ j, ((w j).val : ℤ) * (a.2 j).val := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (by intro j _; ring)
  simp only [delta_formula,height,line,Nat.zero_mul,Nat.add_zero]
  push_cast
  rw [he]
  ring

theorem line_constant (a : Id d L r) (i : ℕ) :
    height a.2 (line a i) = height a.2 (line a 0) := by
  rw [line_height,delta_zero,mul_zero,add_zero]

theorem line_step (w : Directions d r) (a : Id d L r) (i : ℕ) :
    height w (line a (i+1)) = height w (line a i) + delta w a.2 := by
  rw [line_height,line_height w a i]
  push_cast
  ring

theorem different (a b : Id d L r) {i j : ℕ} (he : line a i = line b j)
    (hn : a ≠ b) : height a.2 (line b j) < height a.2 (line b (j+1)) := by
  have hi := layer_eq he
  subst j
  have hd : a.2 ≠ b.2 := fun h => hn (same_start he h)
  rw [line_step]
  exact lt_add_of_pos_right _ (delta_strict hd)

end
end ShortcutComm.Grid
