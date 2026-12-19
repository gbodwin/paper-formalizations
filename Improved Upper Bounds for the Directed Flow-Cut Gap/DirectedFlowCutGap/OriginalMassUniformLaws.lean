import DirectedFlowCutGap.WeakCutExactMarginal

/-! Theorem 33, finite uniform sampling at the original total. These are
existence statements at threshold one. They do not bound the family size
by a near-linear function of the number of vertices or assert bit time. -/
namespace DirectedFlowCutGap.ExactFlowCutGap
open scoped NNReal
open WeakDecomposition (familyLaw familyLaw_marginal)
variable {n : ℕ}

theorem theorem33_vertex (G : Digraph (Fin n)) (w : Fin n → ℝ≥0) :
    ∃ T : ℕ, ∃ ht : 0 < T, ∃ X : Fin T → Finset (Fin n),
      (∀ i, IsIntegralCut G (X i) (thresholdDemands G w)) ∧
      ∀ v, ((familyLaw ht X).toOuterMeasure {Y | v ∈ Y}).toReal ≤
        4 * (vfg n (totalWeight w) : ℝ) * (w v : ℝ) := by
  obtain ⟨T,ht,X,valid,bound⟩ :=
    (vfg_bound n _ G w rfl).exists_finite_vertex_weak_decomposition
  exact ⟨T,ht,X,valid,fun v => (familyLaw_marginal ht X v).trans_le (bound v)⟩

theorem theorem33_edge (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    ∃ T : ℕ, ∃ ht : 0 < T, ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((familyLaw ht X).toOuterMeasure {Y | e ∈ Y}).toReal ≤
        4 * (efg n (totalEdgeWeight G w) : ℝ) * (w e : ℝ) := by
  have factor := efg_bound n _ G w rfl
  obtain ⟨T,ht,X,valid,bound⟩ := exists_finite_nonnegative_mw_family
    (fun e => (actualEdgeWeight G w e : ℝ)) (efg n (totalEdgeWeight G w) : ℝ)
    (fun Y => Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w))
    (fun e => (actualEdgeWeight G w e).coe_nonneg) factor.nonneg factor.real_cost_round
  refine ⟨T,ht,X,valid,fun e => (familyLaw_marginal ht X e).trans_le ((bound e).trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold actualEdgeWeight
  split <;> simp

end DirectedFlowCutGap.ExactFlowCutGap
