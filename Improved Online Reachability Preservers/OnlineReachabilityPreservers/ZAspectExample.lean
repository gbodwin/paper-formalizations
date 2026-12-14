import OnlineReachabilityPreservers.ZAspectIndex

/-! A strict improvement over the entire preceding loss, including
its minimum over both budgets. This compares numerical upper bounds. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Aspect
open Real

theorem cubes {t k : ℕ} (ht : 1 < t) (four : 4 ≤ k) :
    loss k (t^3) (t^2) ≤ (t:ℝ)^(1/4:ℝ) ∧
      (t:ℝ)^(1/4:ℝ) < (t:ℝ)^(10/37:ℝ) ∧
      (t:ℝ)^(10/37:ℝ) = Box.loss k (t^3) (t^2) := by
  have one : 1 < (t:ℝ) := by exact_mod_cast ht
  have tp := zero_lt_one.trans one
  have x := log_pos one
  have lt : t^2 < t^3 := Nat.pow_lt_pow_right ht (by decide)
  refine ⟨(small (by positivity) lt four).2.trans ?_,
    rpow_lt_rpow_of_exponent_lt one (by norm_num),?_⟩
  · push_cast
    rw [log_pow,log_pow,rpow_def_of_pos tp,exp_le_exp]
    push_cast
    exact max_le (by linarith) (by linarith)
  have ne : ¬(t^3 ≤ t^2 ∧ t^2 ≤ (t^3)^2) := fun h => lt.not_ge h.1
  have le : ((t^2:ℕ):ℝ) ≤ (t^3:ℕ) := by exact_mod_cast lt.le
  rw [Box.loss,ite_eq_right ne,Band.loss,max_eq_left le,min_eq_right le,Band.factor,
    halfFullLoss]
  push_cast
  have b : ((t:ℝ)^2)^(5/37:ℝ) = (t:ℝ)^(10/37:ℝ) := by
    rw [rpow_def_of_pos (by positivity),rpow_def_of_pos tp,log_pow]
    push_cast
    congr 1
    ring
  rw [b]
  have hl : 1161/10000 ≤ Band.exponent k := by
    rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl|rfl|h
    · exact Band.values.1.ge
    · rw [Band.values.2.1]; norm_num
    rw [Band.values.2.2 k h]; norm_num
  have hs := (Band.range four).1
  refine le_antisymm (le_min (le_min ?_ le_rfl) (le_min ?_ ?_))
    ((min_le_left ..).trans (min_le_right ..))
  · rw [rpow_def_of_pos tp,rpow_def_of_pos (by positivity),log_pow,exp_le_exp]
    push_cast
    linarith
  · rw [rpow_def_of_pos tp,rpow_def_of_pos (by positivity),log_pow,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl x.le,x]
  rw [rpow_def_of_pos tp,rpow_def_of_pos (by positivity),rpow_def_of_pos (by positivity),
    ← exp_add,exp_le_exp,log_div (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hs x.le,x]

end OnlineReachabilityPreservers.Comparison.Aspect
