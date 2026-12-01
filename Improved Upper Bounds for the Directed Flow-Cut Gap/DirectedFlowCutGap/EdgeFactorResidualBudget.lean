import DirectedFlowCutGap.ExactEdgeFactorSaturation

/-! Pay for the selected heavy arcs directly. The remaining instance can
use the factor at the original budget whenever its actual weight fits. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal BigOperators

theorem factor_of_paid_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (q : V × V → ℝ≥0) (heavy : Finset (V × V))
    (actualHeavy : heavy ⊆ graphEdges G) (K : ℝ≥0)
    (payHeavy : ∀ e ∈ heavy, 1 ≤ K*q e)
    (residual : HasEdgeRoundingFactor (edgeDeletedGraph G heavy) q (K : ℝ)) :
    HasEdgeRoundingFactor G q (K : ℝ) := by
  classical
  let H := edgeDeletedGraph G heavy
  have residualArcs : graphEdges H = graphEdges G \ heavy := by
    ext e
    simp only [H,mem_graphEdges,edgeDeletedGraph,Finset.mem_sdiff]
  refine ⟨K.coe_nonneg,fun c => ?_⟩
  obtain ⟨Y,actual,cut,price⟩ := residual.round c
  change Y ⊆ graphEdges H at actual
  have yResidual : Y ⊆ graphEdges G \ heavy := by simpa only [residualArcs] using actual
  have valid : Y ∪ heavy ⊆ graphEdges G := Finset.union_subset (yResidual.trans Finset.sdiff_subset) actualHeavy
  refine ⟨Y ∪ heavy,valid,?_,?_⟩
  · intro s t far p
    by_cases found : ∃ e ∈ p.edges, e ∈ heavy
    · obtain ⟨e,onPath,selected⟩ := found
      exact ⟨e,onPath,Finset.mem_union_right _ selected⟩
    · have avoids : p.EdgeAvoids heavy := fun e onPath selected => found ⟨e,onPath,selected⟩
      have farResidual : (s,t) ∈ edgeThresholdDemands H q := by
        apply (coe_le_edgeDistance_iff H q s t 1).mpr
        intro path
        exact (coe_le_edgeDistance_iff G q s t 1).mp far path.forgetEdgeDeletion
      obtain ⟨e,onPath,selected⟩ := cut s t farResidual (p.liftEdgeAvoiding heavy avoids)
      exact ⟨e,onPath,Finset.mem_union_left _ selected⟩
  · have disjoint : Disjoint Y heavy := Finset.disjoint_left.mpr fun _ hy hh =>
      (Finset.mem_sdiff.mp (yResidual hy)).2 hh
    have splitCut : edgeCutCost G c (Y ∪ heavy) = edgeCutCost H c Y + ∑ e ∈ heavy, c e := by
      rw [edgeCutCost_eq_sum_of_subset G c valid,Finset.sum_union disjoint,
        edgeCutCost_eq_sum_of_subset H c actual]
    have splitWeight : weightedEdgeCost H c q + (∑ e ∈ heavy, c e*q e) = weightedEdgeCost G c q := by
      unfold weightedEdgeCost
      rw [residualArcs]
      exact Finset.sum_sdiff actualHeavy
    have paid : (∑ e ∈ heavy, c e) ≤ K*(∑ e ∈ heavy, c e*q e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e selected
      calc
        _ = c e*1 := (mul_one _).symm
        _ ≤ c e*(K*q e) := mul_le_mul_of_nonneg_left (payHeavy e selected) bot_le
        _ = _ := by ring
    have residualPaid : edgeCutCost H c Y ≤ K*weightedEdgeCost H c q := by exact_mod_cast price
    have cost : edgeCutCost G c (Y ∪ heavy) ≤ K*weightedEdgeCost G c q := by
      calc
        _ = _ := splitCut
        _ ≤ K*weightedEdgeCost H c q+K*(∑ e ∈ heavy, c e*q e) := add_le_add residualPaid paid
        _ = _ := by rw [← mul_add,splitWeight]
    exact_mod_cast cost

theorem factor_of_residual_budget {n : ℕ} (hn : 0<n)
    (G : Digraph (Fin n)) (q : Fin n × Fin n → ℝ≥0) (heavy : Finset (Fin n × Fin n))
    (actualHeavy : heavy ⊆ graphEdges G) {B : ℝ≥0}
    (paid : ∀ e ∈ heavy, 1 ≤ (efg n B : ℝ≥0)*q e)
    (within : totalEdgeWeight (edgeDeletedGraph G heavy) q ≤ B) :
    HasEdgeRoundingFactor G q (efg n B : ℝ) := by
  have residual := efg_round_atMost hn (edgeDeletedGraph G heavy) q within
  have lifted : HasEdgeRoundingFactor (edgeDeletedGraph G heavy) q ((efg n B : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_natCast] using residual
  simpa only [NNReal.coe_natCast] using factor_of_paid_residual G q heavy actualHeavy (efg n B : ℝ≥0) paid lifted

theorem heavy_cut_of_small_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (q : V × V → ℝ≥0) (heavy : Finset (V × V))
    (small : totalEdgeWeight (edgeDeletedGraph G heavy) q < 1) :
    IsIntegralEdgeCut G heavy (edgeThresholdDemands G q) := by
  classical
  intro s t far path
  by_contra missing
  have avoids : path.EdgeAvoids heavy := fun e inPath selected => missing ⟨e,inPath,selected⟩
  let kept := path.liftEdgeAvoiding heavy avoids
  have reaches : 1 ≤ kept.edgeWeight q :=
    (coe_le_edgeDistance_iff G q s t 1).mp far kept.forgetEdgeDeletion
  exact (not_le_of_gt small) (reaches.trans (kept.edgeWeight_le_total q))

end DirectedFlowCutGap.ExactFlowCutGap
