import DirectedFlowCutGap.CappedThinningFamily
import DirectedFlowCutGap.TunedResidualThinningFamily

/-! Apply the capped mass test to the arcs retained after paying for the
heavy arcs and restricting to original demand paths. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

theorem edge_uniform_tuned_retained_of_capped_thinning {n multiplier : Nat} {cap : ℝ}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (capNonneg : 0 ≤ cap)
    (caps : let a : ℝ := efg n (totalEdgeWeight G w)
      let q := budgetReweight (efg n (totalEdgeWeight G w) * multiplier) w
      ∀ e ∈ graphEdges (tunedDemandResidual G w), CappedQuotaThinning.share (2 * a) (q e : ℝ) ≤ cap)
    (affordable : let a : ℝ := efg n (totalEdgeWeight G w)
      let H := tunedDemandResidual G w
      let q := budgetReweight (efg n (totalEdgeWeight G w) * multiplier) w
      let U := totalEdgeWeight H q
      totalEdgeWeight G w < U → (U : ℝ) - (totalEdgeWeight G w : ℝ) + cap / (2 * a) ≤
        ∑ e ∈ graphEdges H, (q e : ℝ) * CappedQuotaThinning.share (2 * a) (q e : ℝ)) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let H := tunedDemandResidual G w
  by_cases small : W < 1
  · refine ⟨fun _ => ∅,
      fun _ => ⟨Finset.empty_subset _, TinyEdgePreprocessing.empty_cut_of_total_lt_one G w small⟩, ?_⟩
    intro e
    simp
    positivity
  have weightBound : totalEdgeWeight H w ≤ W :=
    Finset.sum_le_sum_of_subset (tunedDemandResidual_subset G w)
  obtain ⟨Y, valid, marginal⟩ :=
    edge_uniform_of_capped_thinning vertices positive H w (le_of_not_gt small)
      weightBound capNonneg caps affordable
  exact lift_tuned_demand_family G w (factorScaledEdgeHorizon_pos n multiplier W) Y valid marginal

end DirectedFlowCutGap.ExactFlowCutGap
