import DirectedFlowCutGap.WeakDecompositionLightTails
import DirectedFlowCutGap.WeakDecompositionPositiveArcCount

/-! Choose the smaller of the positive-arc scale and the scale supplied by
the total capped weight. Both constructions use the original factor. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal BigOperators
open WeakDecomposition

noncomputable section

/-- At the original factor, a uniform edge family has horizon governed
by the smaller of the positive arc count and the vertex count times the
ceiling of the capped total weight. -/
theorem edge_uniform_weight_scaled_horizon {n : ℕ} (hn : 0 < n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    let U := totalEdgeWeight G (fun e => min 1 (w e))
    let α : ℝ := efg n W
    let k := min (max 1 (positiveArcs G w).card) (n*max 1 ⌈(U : ℝ)⌉₊)
    ∃ T ≤ smallMassHorizon n k W α, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let capped (e : Fin n × Fin n) := min 1 (w e)
  let U := totalEdgeWeight G capped
  let α : ℝ := efg n W
  let arcs := max 1 (positiveArcs G w).card
  let height := max 1 ⌈(U : ℝ)⌉₊
  let scale := n*height
  change ∃ T ≤ smallMassHorizon n (min arcs scale) W α, 0 < T ∧
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ)
  by_cases few : arcs ≤ scale
  · rw [min_eq_left few]
    let T := smallMassHorizon n arcs W α
    have positive : 0 < T := Nat.zero_lt_succ _
    obtain ⟨X, valid, marginal⟩ := edge_uniform_at_original_positive_arc_count hn G w
    have supported (i : Fin T) : X i ∈ (familyLaw positive X).support := by
      unfold familyLaw
      exact (PMF.mem_support_map_iff X _ _).mpr ⟨i,by simp,rfl⟩
    refine ⟨T,le_rfl,positive,X,fun i => valid _ (supported i),?_⟩
    intro e
    have bound := marginal e
    rw [familyLaw_marginal] at bound
    have nonnegative : 0 ≤ α*(w e : ℝ) := mul_nonneg (Nat.cast_nonneg _) (w e).coe_nonneg
    exact bound.trans (by linarith)
  · rw [min_eq_right (le_of_not_ge few)]
    have positive : 0 < height := Nat.zero_lt_one.trans_le (le_max_left _ _)
    apply edge_uniform_of_active_light_tails hn (Nat.le_mul_of_pos_right n positive)
    let d := originalLightCutoff scale (efg n W)
    change ((outgoingLightTails G capped d).card : ℝ≥0)*U ≤ (scale : ℝ≥0)
    have tails : (outgoingLightTails G capped d).card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (outgoingLightTails G capped d)
    have weight : U ≤ (height : ℝ≥0) := by
      apply NNReal.coe_le_coe.mp
      simpa only [NNReal.coe_natCast] using (Nat.le_ceil (U : ℝ)).trans
        (Nat.cast_le.mpr (le_max_right 1 ⌈(U : ℝ)⌉₊) : (⌈(U : ℝ)⌉₊ : ℝ) ≤ (height : ℝ))
    simp only [scale, Nat.cast_mul]
    exact mul_le_mul' (Nat.cast_le.mpr tails) weight

end
end DirectedFlowCutGap.ExactFlowCutGap
