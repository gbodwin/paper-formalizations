import DirectedFlowCutGap.ExactEdgeFactorThinning

/-! An explicit radius for an additive increase in the universal edge factor. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

noncomputable def thinningRadius (rate cardCap W : ℝ) : ℝ := rate*W^2/(4*cardCap+2*rate*W)

theorem thinningRadius_mono {rate cardCap W U : ℝ} (ratePos : 0 < rate) (cardNonneg : 0 ≤ cardCap)
    (positive : 0 < W) (order : W ≤ U) : thinningRadius rate cardCap W ≤ thinningRadius rate cardCap U := by
  have Wdenom : 0 < 4*cardCap+2*rate*W := by positivity
  have Udenom : 0 < 4*cardCap+2*rate*U :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) cardNonneg) (mul_pos (mul_pos (by norm_num) ratePos) (positive.trans_le order))
  have square : W*W ≤ U*U := mul_le_mul order order positive.le (positive.trans_le order).le
  have byCount := mul_le_mul_of_nonneg_right square cardNonneg
  have byWeight := mul_le_mul_of_nonneg_right order (mul_nonneg (mul_nonneg ratePos.le (positive.trans_le order).le) positive.le)
  have quad : W^2*(4*cardCap+2*rate*U) ≤ U^2*(4*cardCap+2*rate*W) := by
    nlinarith only [byCount,byWeight]
  unfold thinningRadius
  apply (div_le_div_iff₀ Wdenom Udenom).mpr
  nlinarith only [mul_le_mul_of_nonneg_left quad ratePos.le]

theorem efg_le_of_thinning_radius {n increase : ℕ} (vertices : 0 < n) (increasePos : 0 < increase)
    {W U : ℝ≥0} (size : 2 ≤ ((increase : ℝ)/2)*(W : ℝ))
    (within : (U : ℝ) ≤ (W : ℝ)+thinningRadius ((increase : ℝ)/2) ((n*n : ℕ) : ℝ) (W : ℝ)) :
    efg n U ≤ efg n W+increase := by
  classical
  by_cases small : U ≤ W
  · exact (efg_mono_weight vertices small).trans (Nat.le_add_right _ _)
  let rate : ℝ := (increase : ℝ)/2
  let cap : ℝ := ((n*n : ℕ) : ℝ)
  have ratePos : 0 < rate := by dsimp [rate]; positivity
  have Wpos : 0 < (W : ℝ) := by
    by_contra! notPos
    have nonpositive := mul_nonpos_of_nonneg_of_nonpos ratePos.le notPos
    change 2 ≤ rate*(W : ℝ) at size
    linarith
  have order : (W : ℝ) ≤ (U : ℝ) := NNReal.coe_le_coe.mpr (le_of_not_ge small)
  have radius : (U : ℝ)-(W : ℝ) ≤ thinningRadius rate cap (U : ℝ) := by
    have near : (U : ℝ)-(W : ℝ) ≤ thinningRadius rate cap (W : ℝ) := by
      change (U : ℝ) ≤ (W : ℝ)+thinningRadius rate cap (W : ℝ) at within
      linarith
    exact near.trans (thinningRadius_mono ratePos (by positivity [cap]) Wpos order)
  have den : 0 < 4*cap+2*rate*(U : ℝ) := by have := Wpos.trans_le order; positivity [cap]
  have quota : ((U : ℝ)-(W : ℝ))*(4*cap+2*rate*(U : ℝ)) ≤ rate*(U : ℝ)^2 :=
    (le_div_iff₀ den).mp radius
  have large : 2 ≤ rate*(U : ℝ) := size.trans (mul_le_mul_of_nonneg_left order ratePos.le)
  apply efg_le
  intro G w full
  have count : ((graphEdges G).card : ℝ) ≤ cap := by
    have nCount : (graphEdges G).card ≤ n*n := by
      simpa only [Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ (graphEdges G)
    change ((graphEdges G).card : ℝ) ≤ ((n*n : ℕ) : ℝ)
    exact_mod_cast nCount
  have thinned := graph_rounding_of_thinning vertices G w W ratePos count
    (by rwa [full]) (by rwa [full])
  convert thinned using 1
  push_cast
  dsimp only [rate]
  ring

end DirectedFlowCutGap.ExactFlowCutGap
