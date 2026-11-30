import DirectedFlowCutGap.WeakDecompositionWeightScaledHorizon

/-! An edge whose allowed marginal is at least one can be included in every
cut. Deleting all such edges before building the family can reduce both the
arc count and the total fractional weight that govern its size. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

noncomputable section

def heavyEdges {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) :
    Finset (Fin n × Fin n) := by
  classical
  exact (graphEdges G).filter (fun e => 1 ≤ loss * (w e : ℝ))

theorem mem_heavyEdges {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (loss : ℝ) (e : Fin n × Fin n) :
    e ∈ heavyEdges G w loss ↔ e ∈ graphEdges G ∧ 1 ≤ loss * (w e : ℝ) := by
  classical
  exact Finset.mem_filter

/-- The uniform family is sized using the graph left after deleting the edges
whose original allowed marginal is at least one. The lifted cuts retain the
original threshold demands and the marginal bound at the original factor. -/
theorem edge_uniform_after_deleting_heavy {n : ℕ} (hn : 0 < n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let H := edgeDeletedGraph G (heavyEdges G w (16*α))
    let W := totalEdgeWeight H w
    let U := totalEdgeWeight H (fun e => min 1 (w e))
    let k := min (max 1 (positiveArcs H w).card) (n*max 1 ⌈(U : ℝ)⌉₊)
    ∃ T ≤ smallMassHorizon n k W (efg n W), 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  classical
  let α : ℝ := efg n (totalEdgeWeight G w)
  let heavy := heavyEdges G w (16*α)
  let H := edgeDeletedGraph G heavy
  have residual_subset : graphEdges H ⊆ graphEdges G := by
    intro e present
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1
  have weight_le : totalEdgeWeight H w ≤ totalEdgeWeight G w :=
    Finset.sum_le_sum_of_subset residual_subset
  have factor_le : (efg n (totalEdgeWeight H w) : ℝ) ≤ α := by
    change (efg n (totalEdgeWeight H w) : ℝ) ≤ (efg n (totalEdgeWeight G w) : ℝ)
    exact_mod_cast efg_mono_weight hn weight_le
  obtain ⟨T,horizon,positive,Y,valid,marginal⟩ := edge_uniform_weight_scaled_horizon hn H w
  refine ⟨T,horizon,positive,fun i => Y i ∪ heavy,?_,?_⟩
  · intro i
    refine ⟨Finset.union_subset ((valid i).1.trans residual_subset)
      (fun e present => ((mem_heavyEdges G w (16*α) e).mp present).1),?_⟩
    intro s t far p
    by_cases hit : ∃ e ∈ p.edges, e ∈ heavy
    · obtain ⟨e,onPath,removed⟩ := hit
      exact ⟨e,onPath,Finset.mem_union_right _ removed⟩
    · have avoids : p.EdgeAvoids heavy := fun e onPath removed => hit ⟨e,onPath,removed⟩
      have stillFar : (s,t) ∈ edgeThresholdDemands H w := by
        change (1 : ℝ≥0∞) ≤ edgeDistance H w s t
        change (1 : ℝ≥0∞) ≤ edgeDistance G w s t at far
        rw [← ENNReal.coe_one, coe_le_edgeDistance_iff] at far ⊢
        intro q
        exact far q.forgetEdgeDeletion
      obtain ⟨e,onPath,selected⟩ := (valid i).2 s t stillFar (p.liftEdgeAvoiding heavy avoids)
      exact ⟨e,onPath,Finset.mem_union_left _ selected⟩
  · intro e
    by_cases removed : e ∈ heavy
    · have count : (Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ heavy).card ≤ T :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      have unit : ((Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ heavy).card : ℝ)/(T : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr positive)).mpr (by exact_mod_cast count)
      exact unit.trans ((mem_heavyEdges G w (16*α) e).mp removed).2
    · simp only [Finset.mem_union,removed,or_false]
      refine (marginal e).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factor_le (by norm_num)) (w e).coe_nonneg

end
end DirectedFlowCutGap.ExactFlowCutGap
