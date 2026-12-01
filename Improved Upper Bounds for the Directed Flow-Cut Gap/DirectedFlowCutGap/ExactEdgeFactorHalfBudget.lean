import DirectedFlowCutGap.ExactEdgeFactorSaturation
import DirectedFlowCutGap.ExactFourCycleEdgeFactor

/-! The known gap of at least two on four vertices gives a uniform
saturation budget of half the number of possible nonloop arcs. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal

theorem efg_eq_at_half_nonloop_budget {n : ℕ} (large : 4≤n) {W : ℝ≥0}
    (enough : (((n*(n-1) : ℕ) : ℝ≥0)/2) ≤ W) :
    efg n W = efg n (((n*(n-1) : ℕ) : ℝ≥0)/2) := by
  let M : ℝ≥0 := ((n*(n-1) : ℕ) : ℝ≥0)
  change efg n W = efg n (M/2)
  have twelve : (12 : ℕ) ≤ n*(n-1) :=
    Nat.mul_le_mul large (show 3≤n-1 by omega)
  have largeM : (12 : ℝ≥0) ≤ M := by
    change (12 : ℝ≥0) ≤ ((n*(n-1) : ℕ) : ℝ≥0)
    exact_mod_cast twelve
  have aboveOne : 1<M/2 := (lt_div_iff₀ (by norm_num)).mpr
    ((show (1 : ℝ≥0)*2<12 by norm_num).trans_le largeM)
  have gap : 2≤efg n (M/2) := two_le_efg_of_four_le_of_one_lt large aboveOne
  have width : M≤(M/2)*(efg n (M/2) : ℝ≥0) := by
    calc
      M = (M/2)*2 := (div_mul_cancel₀ _ (by norm_num)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast gap) bot_le
  exact efg_eq_of_budget_mul_factor (by omega) enough (by omega) width

end DirectedFlowCutGap.ExactFlowCutGap
