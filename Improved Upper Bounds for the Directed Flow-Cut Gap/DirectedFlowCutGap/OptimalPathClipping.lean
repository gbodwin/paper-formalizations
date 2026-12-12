import DirectedFlowCutGap.PathMassClippedThinning

/-! Optimize the quadratic lower bound from a positive-support path
over the clipping threshold. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal NNRat

def optimalPathThreshold (a span : ℕ) : ℚ≥0 :=
  (((2 * a - 1 : ℕ) : ℚ≥0)) / ((a : ℚ≥0) * (span : ℚ≥0))

theorem optimalPathThreshold_real {a span : ℕ} (aPos : 0 < a) :
    (optimalPathThreshold a span : ℝ) =
      (2 * (a : ℝ) - 1) / ((a : ℝ) * (span : ℝ)) := by
  have numerator : ((2 * a - 1 : ℕ) : ℝ) = 2 * (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*a)]
    push_cast
    rfl
  simp only [optimalPathThreshold,NNRat.cast_div,NNRat.cast_mul,NNRat.cast_natCast,numerator]

theorem path_mass_affords_optimal_clipping {n a multiplier span : ℕ} {W : ℝ≥0}
    (nPos : 0 < n) (aPos : 0 < a) (positive : 0 < multiplier) (spanPositive : 0 < span)
    (H : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (weightBound : totalEdgeWeight H w ≤ W)
    {s t : Fin n} (demand : (s,t) ∈ edgeThresholdDemands H w) (p : SimplePath H s t)
    (shortEnough : (p.edges.filter fun e => 0 < budgetReweight (a * multiplier) w e).card ≤ span)
    (budget : 2 * (W : ℝ) * (span : ℝ) ≤ (2 * (a : ℝ) - 1)^2 * (multiplier : ℝ)) :
    let q := budgetReweight (a * multiplier) w
    let t : ℝ := optimalPathThreshold a span
    (totalEdgeWeight H q : ℝ) - (W : ℝ) + t ≤
      2 * (a : ℝ) * (∑ e ∈ graphEdges H, (q e : ℝ) * min t (q e : ℝ)) := by
  let k := a * multiplier
  let q := budgetReweight k w
  let alpha : ℝ := a
  let d : ℝ := span
  let delta : ℝ := 2*alpha-1
  let threshold : ℝ := delta / (alpha*d)
  let maximum : ℝ := delta^2 / (2*alpha*d)
  have aReal : 0 < alpha := Nat.cast_pos.mpr aPos
  have dReal : 0 < d := Nat.cast_pos.mpr spanPositive
  have aOne : (1 : ℝ) ≤ alpha := by dsimp [alpha]; exact_mod_cast (Nat.one_le_of_lt aPos)
  have tNonneg : 0 ≤ threshold := div_nonneg (by dsimp [delta]; linarith) (by positivity)
  have kPos : 0 < k := Nat.mul_pos aPos positive
  have kReal : (0 : ℝ) < k := Nat.cast_pos.mpr kPos
  have mass := reweighted_path_clipped_mass nPos kPos H w demand p shortEnough tNonneg
  have excess := reweighted_excess_le kPos H w weightBound
  have room : (W : ℝ) / (k : ℝ) ≤ maximum := by
    unfold maximum
    apply (div_le_div_iff₀ kReal (show 0 < 2*alpha*d by positivity)).mpr
    dsimp only [k,alpha,d,delta]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left budget aReal.le]
  have height : maximum + threshold = 2*alpha*(threshold-d*(threshold^2/4)) := by
    dsimp only [maximum,threshold,delta]
    field_simp [aReal.ne',dReal.ne']
    ring
  have lifted := mul_le_mul_of_nonneg_left mass (show 0 ≤ 2*alpha by positivity)
  dsimp only
  rw [optimalPathThreshold_real aPos]
  change (totalEdgeWeight H q : ℝ) - (W : ℝ) + threshold ≤
    2*alpha*(∑ e ∈ graphEdges H, (q e : ℝ) * min threshold (q e : ℝ))
  exact (add_le_add_left (excess.trans room) threshold).trans (height.le.trans lifted)

end DirectedFlowCutGap.ExactFlowCutGap
