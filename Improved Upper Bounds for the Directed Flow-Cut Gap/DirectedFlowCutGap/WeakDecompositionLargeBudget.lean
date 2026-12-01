import DirectedFlowCutGap.ExactEdgeFactorSaturation

/-! For large enough original budgets, the exact factor at the original
total controls the clipped preprocessing even when clipping raises the total. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal
open WeakDecomposition

theorem edge_uniform_of_budget_mul_factor {n multiplier : ℕ} (hn : 0 < n) (scale : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (positive : 0 < efg n (totalEdgeWeight G w))
    (enough : ((n*(n-1) : ℕ) : ℝ≥0) ≤
      totalEdgeWeight G w*((multiplier*efg n (totalEdgeWeight G w) : ℕ) : ℝ≥0)) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ edgeHorizon n W, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤
          8*(multiplier : ℝ)*α*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let V := totalEdgeWeight G (clippedWeight w)
  let factor := efg n W
  let allowance := multiplier*factor
  have positiveAllowance : 0 < allowance := Nat.mul_pos scale positive
  have known : factor≤allowance := by
    calc
      factor = 1*factor := (one_mul _).symm
      _ ≤ allowance := Nat.mul_le_mul_right _ scale
  have compared : efg n V ≤ allowance := efg_le_of_budget_mul_bound hn positiveAllowance known enough V
  have comparedReal : (efg n V : ℝ) ≤ (multiplier : ℝ)*(factor : ℝ) := by
    exact_mod_cast (show efg n V ≤ multiplier*factor from compared)
  obtain ⟨T,horizon,nonempty,X,valid,marginal⟩ := edge_uniform_at_clipped_preprocessed_weight hn G w
  refine ⟨T,horizon,nonempty,X,valid,fun e => (marginal e).trans ?_⟩
  calc
    8*(efg n V : ℝ)*(w e : ℝ) ≤ 8*((multiplier : ℝ)*(factor : ℝ))*(w e : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left comparedReal (by norm_num)) (w e).coe_nonneg
    _ = _ := by ring

end DirectedFlowCutGap.ExactFlowCutGap
