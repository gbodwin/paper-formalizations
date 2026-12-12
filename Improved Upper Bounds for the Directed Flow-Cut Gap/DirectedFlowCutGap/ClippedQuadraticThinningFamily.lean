import DirectedFlowCutGap.CappedQuotaThinning
import DirectedFlowCutGap.QuadraticResidualThinningFamily

/-! A threshold can cap each fractional deletion share. Using a threshold below the
heaviest reweighted arc reduces the allowance reserved for costly items. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

theorem edge_factor_of_light_clipped_quadratic_mass {n multiplier : Nat} {W threshold : ℝ≥0}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (H : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (one : 1 ≤ W)
    (light : ∀ e ∈ graphEdges H, 40 * (efg n W : ℝ) * (w e : ℝ) < 1)
    (affordable : let a := efg n W
      let q := budgetReweight (a * multiplier) w
      let U := totalEdgeWeight H q
      W < U → (U : ℝ) - (W : ℝ) + (threshold : ℝ) ≤
        2 * (a : ℝ) * (∑ e ∈ graphEdges H, (q e : ℝ) * min (threshold : ℝ) (q e : ℝ))) :
    HasEdgeRoundingFactor H (budgetReweight (efg n W * multiplier) w) ((5 * efg n W : Nat) : ℝ) := by
  let a := efg n W
  let q := budgetReweight (a * multiplier) w
  let rate := 2 * (a : ℝ)
  let fraction (e : Fin n × Fin n) := rate * min (threshold : ℝ) (q e : ℝ)
  have nPos : 0 < n := by omega
  have aPos : 0 < a := efg_pos_of_big_budget vertices one
  have ratePos : 0 < rate := mul_pos (by norm_num) (Nat.cast_pos.mpr aPos)
  have fractionBound (e : Fin n × Fin n) : fraction e ≤ rate * (q e : ℝ) :=
    mul_le_mul_of_nonneg_left (min_le_right ..) ratePos.le
  have fractionUnit (e : Fin n × Fin n) (present : e ∈ graphEdges H) :
      0 ≤ fraction e ∧ fraction e ≤ 1 := by
    refine ⟨mul_nonneg ratePos.le (le_min (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)), ?_⟩
    have small := light_budgetReweight_share (Nat.mul_pos aPos positive) w (light e present)
    exact (fractionBound e).trans (small.trans (by norm_num))
  have raw : HasEdgeRoundingFactor H q ((a : ℝ) + 2 * rate) := by
    apply graph_rounding_of_affordable_thinning nPos H q W ratePos (graphEdges H) (fun _ h => h)
    intro exceeds c
    have quotaPos : 0 < (totalEdgeWeight H q : ℝ) - (W : ℝ) :=
      sub_pos.mpr (by exact_mod_cast exceeds)
    refine CappedQuotaThinning.exists_deletion_with_shares (graphEdges H)
      (fun e => (q e : ℝ)) (fun e => (c e : ℝ)) fraction ratePos quotaPos
      (cap := rate * (threshold : ℝ)) (mul_nonneg ratePos.le (NNReal.coe_nonneg _))
      (fun _ _ => NNReal.coe_nonneg _) (fun _ _ => NNReal.coe_nonneg _) fractionUnit
      (fun e _ => fractionBound e) (fun e _ => mul_le_mul_of_nonneg_left (min_le_left ..) ratePos.le) ?_
    have budget := affordable exceeds
    have cancel : rate * (threshold : ℝ) / rate = (threshold : ℝ) := by
      field_simp [ratePos.ne']
    rw [cancel]
    refine budget.trans_eq ?_
    change rate * (∑ e ∈ graphEdges H, (q e : ℝ) * min (threshold : ℝ) (q e : ℝ)) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold fraction
    ring
  convert raw using 1
  push_cast
  dsimp only [rate]
  ring

end DirectedFlowCutGap.ExactFlowCutGap
