import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! The preprocessing works at a budget of at most twice the original total.
This gives an explicit sufficient factor comparison for a vertex-count family
at the original total on arbitrary graphs. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal BigOperators
open WeakDecomposition

theorem preprocessed_total_le_twice {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    totalEdgeWeight G (TinyEdgePreprocessing.weight w) ≤ 2*totalEdgeWeight G w := by
  classical
  unfold totalEdgeWeight
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => TinyEdgePreprocessing.weight_le_twice w e

/-- Every original threshold pair is cut by each family member. The horizon
uses the original mass and the marginal factor is evaluated at twice that mass. -/
theorem edge_uniform_at_doubled_weight {n : ℕ} (hn : 0<n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n (2*W)
    ∃ T ≤ edgeHorizon n W, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 8*α*(w e : ℝ) := by
  classical
  dsimp only
  obtain ⟨T, bound, positive, X, hit, marginal⟩ := edge_uniform_at_preprocessed_weight hn G w
  have compare : (efg n (totalEdgeWeight G (TinyEdgePreprocessing.weight w)) : ℝ) ≤
      (efg n (2*totalEdgeWeight G w) : ℝ) := by
    exact_mod_cast efg_mono_weight hn (preprocessed_total_le_twice G w)
  exact ⟨T,bound,positive,X,hit,fun e =>
    (marginal e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left compare (by norm_num)) (w e).coe_nonneg)⟩

theorem edge_uniform_of_doubling_comparison {n : ℕ} (hn : 0<n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (loss : ℝ)
    (compare : (efg n (2*totalEdgeWeight G w) : ℝ) ≤ loss*(efg n (totalEdgeWeight G w) : ℝ)) :
    ∃ T ≤ edgeHorizon n (totalEdgeWeight G w), 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤
          8*loss*(efg n (totalEdgeWeight G w) : ℝ)*(w e : ℝ) := by
  classical
  obtain ⟨T,bound,positive,X,hit,marginal⟩ := edge_uniform_at_doubled_weight hn G w
  refine ⟨T,bound,positive,X,hit,fun e => (marginal e).trans ?_⟩
  rw [mul_assoc 8 loss]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left compare (by norm_num)) (w e).coe_nonneg

end DirectedFlowCutGap.ExactFlowCutGap
