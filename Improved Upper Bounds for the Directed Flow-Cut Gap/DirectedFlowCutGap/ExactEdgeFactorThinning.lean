import DirectedFlowCutGap.AffordableQuotaThinning
import DirectedFlowCutGap.ExactEdgeWeightPadding

/-! Price-dependent deletion transfers an exact edge rounding bound across
an explicit increase in the total weight budget. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

private theorem residual_arc_set {n : ℕ} (G : Digraph (Fin n)) (removed : Finset (Fin n × Fin n)) :
    graphEdges (edgeDeletedGraph G removed) = graphEdges G \ removed := by
  ext e
  simp only [mem_graphEdges,edgeDeletedGraph,Finset.mem_sdiff]

private theorem cut_lift_after_thinning {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (removed residual : Finset (Fin n × Fin n))
    (cut : IsIntegralEdgeCut (edgeDeletedGraph G removed) residual
      (edgeThresholdDemands (edgeDeletedGraph G removed) w)) :
    IsIntegralEdgeCut G (residual ∪ removed) (edgeThresholdDemands G w) := by
  intro s t far path
  by_cases found : ∃ e ∈ path.edges, e ∈ removed
  · obtain ⟨e,onPath,selected⟩ := found
    exact ⟨e,onPath,Finset.mem_union_right _ selected⟩
  · have avoids : path.EdgeAvoids removed := fun e onPath selected => found ⟨e,onPath,selected⟩
    have farResidual : (s,t) ∈ edgeThresholdDemands (edgeDeletedGraph G removed) w := by
      apply (coe_le_edgeDistance_iff (edgeDeletedGraph G removed) w s t 1).mpr
      intro residualPath
      exact (coe_le_edgeDistance_iff G w s t 1).mp far residualPath.forgetEdgeDeletion
    obtain ⟨e,onPath,selected⟩ := cut s t farResidual (path.liftEdgeAvoiding removed avoids)
    exact ⟨e,onPath,Finset.mem_union_left _ selected⟩

/-- An affordable deletion oracle restores the original weight budget in
each price query. The residual uses the original universal factor. -/
theorem graph_rounding_of_affordable_thinning {n : Nat} (hn : 0 < n) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (W : ℝ≥0) {rate : ℝ} (positive : 0 < rate)
    (active : Finset (Fin n × Fin n)) (actual : active ⊆ graphEdges G)
    (affordable : W < totalEdgeWeight G w → ∀ c : Fin n × Fin n → ℝ≥0,
      ∃ removed ⊆ active, ((totalEdgeWeight G w : ℝ) - (W : ℝ)) ≤ ∑ e ∈ removed, (w e : ℝ) ∧
        ∑ e ∈ removed, (c e : ℝ) ≤ 2 * rate * ∑ e ∈ active, (c e : ℝ) * (w e : ℝ)) :
    HasEdgeRoundingFactor G w ((efg n W : ℝ) + 2 * rate) := by
  classical
  by_cases small : totalEdgeWeight G w ≤ W
  · refine ⟨by positivity,fun c => ?_⟩
    obtain ⟨X, actual, valid, price⟩ := (efg_round_atMost hn G w small).round c
    refine ⟨X,actual,valid,price.trans ?_⟩
    have objective : 0 ≤ (weightedEdgeCost G c w : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) objective
  refine ⟨by positivity,fun c => ?_⟩
  obtain ⟨removed,removedInActive,removedMass,fee⟩ := affordable (lt_of_not_ge small) c
  have removedSubset : removed ⊆ graphEdges G := removedInActive.trans actual
  have priceBound : (∑ e ∈ active, (c e : ℝ)*(w e : ℝ)) ≤ (weightedEdgeCost G c w : ℝ) := by
    unfold weightedEdgeCost
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg actual (fun _ _ _ => by positivity)
  let H := edgeDeletedGraph G removed
  have arcs : graphEdges H = graphEdges G \ removed := residual_arc_set G removed
  have budget : totalEdgeWeight H w ≤ W := by
    have split : totalEdgeWeight H w + ∑ e ∈ removed, w e = totalEdgeWeight G w := by
      unfold totalEdgeWeight
      rw [arcs]
      exact Finset.sum_sdiff removedSubset
    have splitReal := congrArg (fun x : ℝ≥0 => (x : ℝ)) split
    simp only [totalEdgeWeight,NNReal.coe_add,NNReal.coe_sum] at splitReal
    apply NNReal.coe_le_coe.mp
    simp only [totalEdgeWeight,NNReal.coe_sum]
    simp only [totalEdgeWeight,NNReal.coe_sum] at removedMass
    linarith [removedMass]
  obtain ⟨Y,actual,valid,price⟩ := (efg_round_atMost hn H w budget).round c
  have yOutside : Y ⊆ graphEdges G \ removed := by simpa only [arcs] using actual
  have supported : Y ∪ removed ⊆ graphEdges G := Finset.union_subset (yOutside.trans Finset.sdiff_subset) removedSubset
  refine ⟨Y ∪ removed,supported,cut_lift_after_thinning G w removed Y valid,?_⟩
  have disjoint : Disjoint Y removed := Finset.disjoint_left.mpr (fun _ hy hr => (Finset.mem_sdiff.mp (yOutside hy)).2 hr)
  have sumCost : edgeCutCost G c (Y ∪ removed) = edgeCutCost H c Y + ∑ e ∈ removed, c e := by
    rw [edgeCutCost_eq_sum_of_subset G c supported,Finset.sum_union disjoint,edgeCutCost_eq_sum_of_subset H c actual]
  have objective : weightedEdgeCost H c w ≤ weightedEdgeCost G c w := by
    unfold weightedEdgeCost
    rw [arcs]
    exact Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have pay := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr objective) (Nat.cast_nonneg (efg n W))
  have feeReal : (∑ e ∈ removed, (c e : ℝ)) ≤ 2*rate*(weightedEdgeCost G c w : ℝ) := by
    exact fee.trans (mul_le_mul_of_nonneg_left priceBound (by positivity))
  rw [sumCost,NNReal.coe_add,NNReal.coe_sum]
  linarith

theorem graph_rounding_of_core_thinning {n : ℕ} (hn : 0 < n) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (W : ℝ≥0) {rate cardCap : ℝ} (positive : 0 < rate)
    (active : Finset (Fin n × Fin n)) (actual : active ⊆ graphEdges G)
    (count : (active.card : ℝ) ≤ cardCap)
    (size : 2 ≤ rate*∑ e ∈ active, (w e : ℝ))
    (quota : ((totalEdgeWeight G w : ℝ)-(W : ℝ))*
      (4*cardCap+2*rate*(∑ e ∈ active, (w e : ℝ))) ≤ rate*(∑ e ∈ active, (w e : ℝ))^2) :
    HasEdgeRoundingFactor G w ((efg n W : ℝ)+2*rate) := by
  apply graph_rounding_of_affordable_thinning hn G w W positive active actual
  intro large c
  have quotaPos : 0 < (totalEdgeWeight G w : ℝ)-(W : ℝ) :=
    sub_pos.mpr (by exact_mod_cast large)
  exact AffordableQuotaThinning.exists_deletion active
    (fun e => (w e : ℝ)) (fun e => (c e : ℝ)) positive quotaPos (fun _ _ => by positivity)
    (fun _ _ => by positivity) size count quota

theorem graph_rounding_of_thinning_on {n : ℕ} (hn : 0 < n) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (W : ℝ≥0) {rate cardCap : ℝ} (positive : 0 < rate)
    (active : Finset (Fin n × Fin n)) (actual : active ⊆ graphEdges G)
    (zeroOutside : ∀ e ∈ graphEdges G, e ∉ active → w e = 0)
    (count : (active.card : ℝ) ≤ cardCap)
    (size : 2 ≤ rate*(totalEdgeWeight G w : ℝ))
    (quota : ((totalEdgeWeight G w : ℝ)-(W : ℝ))*
      (4*cardCap+2*rate*(totalEdgeWeight G w : ℝ)) ≤ rate*(totalEdgeWeight G w : ℝ)^2) :
    HasEdgeRoundingFactor G w ((efg n W : ℝ)+2*rate) := by
  have massSame : (∑ e ∈ active, (w e : ℝ)) = (totalEdgeWeight G w : ℝ) := by
    unfold totalEdgeWeight
    push_cast
    exact Finset.sum_subset actual (fun e present outside => by simp [zeroOutside e present outside])
  exact graph_rounding_of_core_thinning hn G w W positive active actual count
    (massSame.symm ▸ size) (by rwa [massSame])

theorem graph_rounding_of_thinning {n : ℕ} (hn : 0 < n) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (W : ℝ≥0) {rate cardCap : ℝ} (positive : 0 < rate)
    (count : ((graphEdges G).card : ℝ) ≤ cardCap)
    (size : 2 ≤ rate*(totalEdgeWeight G w : ℝ))
    (quota : ((totalEdgeWeight G w : ℝ)-(W : ℝ))*
      (4*cardCap+2*rate*(totalEdgeWeight G w : ℝ)) ≤ rate*(totalEdgeWeight G w : ℝ)^2) :
    HasEdgeRoundingFactor G w ((efg n W : ℝ)+2*rate) :=
  graph_rounding_of_thinning_on hn G w W positive (graphEdges G) (fun _ member => member)
    (fun _ present outside => False.elim (outside present)) count size quota

end DirectedFlowCutGap.ExactFlowCutGap
