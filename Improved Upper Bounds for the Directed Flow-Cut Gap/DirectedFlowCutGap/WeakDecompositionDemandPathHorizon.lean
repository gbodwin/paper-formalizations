import DirectedFlowCutGap.WeakDecompositionHeavyEdgeHorizon

/-! Keep only the edges of residual simple paths for an original threshold
demand. This restriction can shrink the uniform family's horizon on a dense
input without charging discarded edges to any marginal. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

noncomputable section

def demandPathEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (demands : Set (V × V)) : Finset (V × V) := by
  classical
  exact (graphEdges G).filter fun e =>
    ∃ s t, (s,t) ∈ demands ∧ ∃ p : SimplePath G s t, e ∈ p.edges

theorem SimplePath.edges_subset_demandPathEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {demands : Set (V × V)} {s t : V}
    (p : SimplePath G s t) (demand : (s,t) ∈ demands) :
    p.edges ⊆ demandPathEdges G demands := by
  classical
  intro e member
  exact Finset.mem_filter.mpr ⟨(mem_graphEdges G e).mpr (p.edge_adj member),s,t,demand,p,member⟩

/-- First include the edges whose original marginal cap is at least one.
The remaining family depends on the graph of paths for the original demands
that avoid those edges. The marginal factor stays at the original total. -/
theorem edge_uniform_after_retaining_demand_paths {n : ℕ} (hn : 0 < n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let R := edgeDeletedGraph G (heavyEdges G w (16*α))
    let H := restrictEdges R (demandPathEdges R (edgeThresholdDemands G w))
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
  let R := edgeDeletedGraph G heavy
  let D := edgeThresholdDemands G w
  let kept := demandPathEdges R D
  let H := restrictEdges R kept
  have subset : graphEdges H ⊆ graphEdges G := by
    intro e present
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1.1
  have weight_le : totalEdgeWeight H w ≤ totalEdgeWeight G w := Finset.sum_le_sum_of_subset subset
  have factor_le : (efg n (totalEdgeWeight H w) : ℝ) ≤ α := by
    change (efg n (totalEdgeWeight H w) : ℝ) ≤ (efg n (totalEdgeWeight G w) : ℝ)
    exact_mod_cast efg_mono_weight hn weight_le
  have fractional : IsFractionalEdgeCut H w D := by
    have original : IsFractionalEdgeCut G w D := fun _ _ far => far
    rw [isFractionalEdgeCut_iff] at original ⊢
    intro s t far p
    exact original s t far p.forgetRestriction.forgetEdgeDeletion
  obtain ⟨T,horizon,positive,Y,valid,marginal⟩ := edge_uniform_weight_scaled_horizon hn H w
  refine ⟨T,horizon,positive,fun i => Y i ∪ heavy,?_,?_⟩
  · intro i
    refine ⟨Finset.union_subset ((valid i).1.trans subset)
      (fun e present => ((mem_heavyEdges G w (16*α) e).mp present).1),?_⟩
    intro s t far p
    by_cases hit : ∃ e ∈ p.edges, e ∈ heavy
    · obtain ⟨e,onPath,removed⟩ := hit
      exact ⟨e,onPath,Finset.mem_union_right _ removed⟩
    · have avoids : p.EdgeAvoids heavy := fun e onPath removed => hit ⟨e,onPath,removed⟩
      let residual := p.liftEdgeAvoiding heavy avoids
      let retained := residual.restrictTo kept (SimplePath.edges_subset_demandPathEdges residual far)
      obtain ⟨e,onPath,selected⟩ := (valid i).2 s t (fractional s t far) retained
      exact ⟨e,onPath,Finset.mem_union_left _ selected⟩
  · intro e
    by_cases removed : e ∈ heavy
    · have count : (Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ heavy).card ≤ T :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      have unit : ((Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ heavy).card : ℝ)/(T : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr positive)).mpr (by exact_mod_cast count)
      exact unit.trans ((mem_heavyEdges G w (16*α) e).mp removed).2
    · simp only [Finset.mem_union,removed,or_false]
      exact (marginal e).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left factor_le (by norm_num)) (w e).coe_nonneg)

end
end DirectedFlowCutGap.ExactFlowCutGap
