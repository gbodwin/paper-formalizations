import DirectedFlowCutGap.CappedQuotaThinning
import DirectedFlowCutGap.ExactEdgeFactorThinning
import DirectedFlowCutGap.WeakDecompositionCriticalBudgets

/-! The exact capped mass of the reweighted graph can pay for restoring
the original budget while constructing its finite uniform family. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

theorem edge_factor_of_capped_thinning {n multiplier : Nat} {W : ℝ≥0} {cap : ℝ}
    (vertices : 2 ≤ n) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ W)
    (capNonneg : 0 ≤ cap)
    (caps : let a : ℝ := efg n W
      let q := budgetReweight (efg n W * multiplier) w
      ∀ e ∈ graphEdges G, CappedQuotaThinning.share (2 * a) (q e : ℝ) ≤ cap)
    (affordable : let a : ℝ := efg n W
      let q := budgetReweight (efg n W * multiplier) w
      let U := totalEdgeWeight G q
      W < U → (U : ℝ) - (W : ℝ) + cap / (2 * a) ≤
        ∑ e ∈ graphEdges G, (q e : ℝ) * CappedQuotaThinning.share (2 * a) (q e : ℝ)) :
    HasEdgeRoundingFactor G (budgetReweight (efg n W * multiplier) w) ((5 * efg n W : Nat) : ℝ) := by
  classical
  let a := efg n W
  let q := budgetReweight (a * multiplier) w
  have nPos : 0 < n := by omega
  have aPos : 0 < a := efg_pos_of_big_budget vertices totalOne
  have ratePos : 0 < 2 * (a : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr aPos)
  have raw : HasEdgeRoundingFactor G q ((a : ℝ) + 2 * (2 * (a : ℝ))) := by
    apply graph_rounding_of_affordable_thinning nPos G q W ratePos (graphEdges G) (fun _ h => h)
    intro exceeds c
    have quotaPos : 0 < (totalEdgeWeight G q : ℝ) - (W : ℝ) :=
      sub_pos.mpr (by exact_mod_cast exceeds)
    exact CappedQuotaThinning.exists_deletion (graphEdges G)
      (fun e => (q e : ℝ)) (fun e => (c e : ℝ)) ratePos quotaPos capNonneg
      (fun _ _ => NNReal.coe_nonneg _) (fun _ _ => NNReal.coe_nonneg _) caps (affordable exceeds)
  convert raw using 1
  push_cast
  ring

theorem edge_uniform_of_capped_thinning {n multiplier : Nat} {W : ℝ≥0} {cap : ℝ}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (totalOne : 1 ≤ W) (weightBound : totalEdgeWeight G w ≤ W)
    (capNonneg : 0 ≤ cap)
    (caps : let a : ℝ := efg n W
      let q := budgetReweight (efg n W * multiplier) w
      ∀ e ∈ graphEdges G, CappedQuotaThinning.share (2 * a) (q e : ℝ) ≤ cap)
    (affordable : let a : ℝ := efg n W
      let q := budgetReweight (efg n W * multiplier) w
      let U := totalEdgeWeight G q
      W < U → (U : ℝ) - (W : ℝ) + cap / (2 * a) ≤
        ∑ e ∈ graphEdges G, (q e : ℝ) * CappedQuotaThinning.share (2 * a) (q e : ℝ)) :
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) := by
  let a := efg n W
  have nPos : 0 < n := by omega
  have aPos : 0 < a := efg_pos_of_big_budget vertices totalOne
  have aLe : a ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
  have oracle := edge_factor_of_capped_thinning vertices G w totalOne capNonneg caps affordable
  obtain ⟨X, valid, marginal⟩ := edge_uniform_of_certified_factor_scale_atMost
    nPos positive aPos aLe (by omega : a ≤ 5 * a) G w weightBound oracle
  refine ⟨X, valid, fun e => (marginal e).trans ?_⟩
  push_cast
  change 8 * (5 * (a : ℝ)) * (w e : ℝ) ≤ 40 * (a : ℝ) * (w e : ℝ)
  nlinarith

end DirectedFlowCutGap.ExactFlowCutGap
