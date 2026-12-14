import OnlineReachabilityPreservers.DimensionLog

/-! Select the best integer dimension in the whole family of box estimates.
No bound on h is needed. Either maximizer can be used at a tie. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real
variable {x y : ℝ} {h j : ℕ}

def Peak (x y : ℝ) (h : ℕ) :=
  0 < h ∧ h*(2*x-y) ≤ 2*y ∧ 2*y ≤ ((h:ℝ)+1)*(2*x-y)

theorem pick (xy : x ≤ y) (gap : y < 2*x) : Peak x y ⌊2*y/(2*x-y)⌋₊ := by
  have d : 0 < 2*x-y := by linarith
  have one : 1 ≤ 2*y/(2*x-y) := (le_div_iff₀ d).mpr (by linarith)
  exact ⟨Nat.floor_pos.mpr one,
    (le_div_iff₀ d).mp (Nat.floor_le (zero_le_one.trans one)),
    ((div_lt_iff₀ d).mp (Nat.lt_floor_add_one _)).le⟩

theorem adjacent :
    gain x y h ≤ gain x y (h+1) ↔ ((h:ℝ)+1)*(2*x-y) ≤ 2*y := by
  unfold gain
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro le
    apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)+2 by positivity)
    linarith only [le]
  · intro le
    linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ (h:ℝ)+2 by positivity)]

theorem Peak.best (opt : Peak x y h) (gap : y < 2*x) (j : ℕ) :
    gain x y j ≤ gain x y h := by
  have d : 0 < 2*x-y := by linarith
  rcases le_total j h with left|right
  · induction left using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j lt ih =>
      have le : (j:ℝ)+1 ≤ h := by exact_mod_cast lt
      exact le_trans (adjacent.mpr ((mul_le_mul_of_nonneg_right le d.le).trans opt.2.1)) ih
  induction j, right using Nat.le_induction with
  | base => exact le_rfl
  | succ j le ih =>
    refine le_trans ?_ ih
    unfold gain
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have q := opt.2.2.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (show (h:ℝ) ≤ j by exact_mod_cast le) 1) d.le)
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (j:ℝ)+2 by positivity)]

end OnlineReachabilityPreservers.Comparison.Box
