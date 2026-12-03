import DirectedFlowCutGap.WeakDecompositionLightBudget
import DirectedFlowCutGap.ExactNearUnitEdgeFactor

namespace DirectedFlowCutGap.ExactFlowCutGap
open scoped NNReal BigOperators
open WeakDecomposition
noncomputable section

private def arcs : Finset (Fin 5 × Fin 5) := {(0,1),(0,2),(0,3),(4,0)}

private def sampleGraph : Digraph (Fin 5) where
  Adj u v := (u,v) ∈ arcs

private def sampleWeight (e : Fin 5 × Fin 5) : ℝ≥0 :=
  if e = (0,1) then 1/128
  else if e = (0,2) ∨ e = (0,3) then 1/16
  else if e = (4,0) then 127/128 else 0

private def sampleCutoff (u : Fin 5) : ℝ≥0 :=
  if u = 0 then 1/16 else 1/40

private theorem edges : graphEdges sampleGraph = arcs := by
  ext e
  exact mem_graphEdges sampleGraph e

private theorem total : totalEdgeWeight sampleGraph sampleWeight = 9/8 := by
  unfold totalEdgeWeight
  rw [edges]
  norm_num [arcs, sampleWeight, Finset.sum_insert]

private theorem sampleClipped : (fun e => min 1 (sampleWeight e)) = sampleWeight := by
  funext e
  apply min_eq_right
  unfold sampleWeight
  split
  · exact_mod_cast (show (1:ℝ)/128 ≤ 1 by norm_num)
  split
  · exact_mod_cast (show (1:ℝ)/16 ≤ 1 by norm_num)
  split
  · exact_mod_cast (show (127:ℝ)/128 ≤ 1 by norm_num)
  · exact bot_le

private theorem sampleFactor : efg 5 (totalEdgeWeight sampleGraph sampleWeight) = 2 := by
  rw [total]
  apply efg_eq_two_of_small_surplus (by decide)
  · norm_num
  · have one : (1 : ℝ≥0) ≤ 9/8 := le_of_lt (by norm_num)
    apply NNReal.coe_le_coe.mp
    push_cast [NNReal.coe_sub one]
    norm_num

private theorem sampleLoss :
    tailLightLoss sampleGraph sampleWeight sampleCutoff ≤ 1/16 := by
  classical
  have lost := tail_light_loss_le_selected sampleGraph sampleWeight sampleCutoff {0} ?_
  · simpa [sampleCutoff] using lost
  · intro u absent v
    have nonzero : u ≠ 0 := by simpa using absent
    fin_cases u <;> fin_cases v <;>
      norm_num [tailLightWeight, lightWeight, sampleCutoff, actualEdgeWeight,
        sampleGraph, sampleWeight, arcs] at *

private theorem sampleDropped :
    (∑ e, tailLightWeight sampleGraph sampleWeight sampleCutoff e) = 17/128 := by
  classical
  rw [Fintype.sum_prod_type]
  have tiny : (1:ℝ≥0)/128 ≤ 1/16 := by exact_mod_cast (show (1:ℝ)/128 ≤ 1/16 by norm_num)
  have retained : ¬ (127:ℝ≥0)/128 ≤ 1/40 := by exact_mod_cast (show ¬ (127:ℝ)/128 ≤ 1/40 by norm_num)
  norm_num [Fin.sum_univ_succ, tailLightWeight, lightWeight, sampleCutoff, tiny, retained,
    actualEdgeWeight, sampleGraph, sampleWeight, arcs]

theorem tail_budget_example :
    ∃ T ≤ smallMassHorizon 5 5 (9/8 : ℝ≥0) 2, 0<T ∧
      ∃ X : Fin T → Finset (Fin 5 × Fin 5),
        (∀ i, X i ⊆ graphEdges sampleGraph ∧ IsIntegralEdgeCut sampleGraph (X i)
          (edgeThresholdDemands sampleGraph sampleWeight)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 32*(sampleWeight e : ℝ) := by
  have result := edge_uniform_of_tail_light_budget_at_scale (n := 5) (k := 5)
    (by decide) le_rfl sampleGraph sampleWeight (by rw [sampleFactor]; decide)
    sampleCutoff ?_ ?_ ?_
  · have factorAtWeight : efg 5 (9/8 : ℝ≥0) = 2 := by rw [← total, sampleFactor]
    simpa [total, factorAtWeight, show (16:ℝ)*2=32 by norm_num] using result
  · intro u
    rw [sampleFactor]
    by_cases zero : u = 0
    · simp only [sampleCutoff, zero, ite_true]
      change ((4:ℝ≥0)*2*5)⁻¹ ≤ 1/16
      exact_mod_cast (show ((4:ℝ)*2*5)⁻¹ ≤ 1/16 by norm_num)
    · norm_num [sampleCutoff, zero, originalLightCutoff]
  · rw [sampleClipped]
    exact sampleLoss.trans (by exact_mod_cast (show (1:ℝ)/16 ≤ 1/4 by norm_num))
  · simp only [sampleClipped]
    change totalEdgeWeight sampleGraph sampleWeight ≤
      (1-tailLightLoss sampleGraph sampleWeight sampleCutoff) * totalEdgeWeight sampleGraph sampleWeight +
        ∑ e, tailLightWeight sampleGraph sampleWeight sampleCutoff e
    rw [total, sampleDropped]
    have loss := sampleLoss
    have floor : (15/16 : ℝ≥0) ≤ 1-tailLightLoss sampleGraph sampleWeight sampleCutoff := by
      apply le_tsub_of_add_le_left
      exact (add_le_add_left loss (15/16 : ℝ≥0)).trans (by norm_num)
    calc
      (9/8 : ℝ≥0) ≤ (15/16)*(9/8)+(17/128) := by
        exact_mod_cast (show (9:ℝ)/8 ≤ (15/16)*(9/8)+(17/128) by norm_num)
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right floor (show 0 ≤ (9/8 : ℝ≥0) from bot_le)) le_rfl

private theorem sampleUniformDropped :
    (∑ e, lightWeight sampleGraph sampleWeight (originalLightCutoff 5 2) e) = 1/128 := by
  classical
  have tiny : (1:ℝ≥0)/128 ≤ 1/40 := by exact_mod_cast (show (1:ℝ)/128 ≤ 1/40 by norm_num)
  have kept : ¬ (1:ℝ≥0)/16 ≤ 1/40 := by exact_mod_cast (show ¬ (1:ℝ)/16 ≤ 1/40 by norm_num)
  have heavy : ¬ (127:ℝ≥0)/128 ≤ 1/40 := by exact_mod_cast (show ¬ (127:ℝ)/128 ≤ 1/40 by norm_num)
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ, lightWeight, originalLightCutoff, actualEdgeWeight, sampleGraph,
    sampleWeight, arcs, tiny, kept, heavy, show ((40:ℝ≥0)⁻¹) = 1/40 from (one_div _).symm]

/-- At the same horizon parameter, the common-cutoff budget certificate
fails for the five-vertex example. The per-tail certificate succeeds. -/
theorem tail_budget_example_uniform_guard_fails :
    ¬ totalEdgeWeight sampleGraph sampleWeight ≤
      (1-outgoingLightLoss sampleGraph sampleWeight (originalLightCutoff 5 2)) *
        totalEdgeWeight sampleGraph sampleWeight +
          ∑ e, lightWeight sampleGraph sampleWeight (originalLightCutoff 5 2) e := by
  have tiny : (1:ℝ≥0)/128 ≤ 1/40 := by exact_mod_cast (show (1:ℝ)/128 ≤ 1/40 by norm_num)
  have admitted := light_weight_le_outgoing_loss sampleGraph sampleWeight (originalLightCutoff 5 2) (0,1)
  have cutoffValue : originalLightCutoff 5 2 = (1:ℝ≥0)/40 := by
    unfold originalLightCutoff
    norm_num
  have edge : sampleGraph.Adj 0 1 := by simp [sampleGraph, arcs]
  have weight : sampleWeight (0,1) = 1/128 := by simp [sampleWeight]
  have value : lightWeight sampleGraph sampleWeight (originalLightCutoff 5 2) (0,1) = 1/128 := by
    unfold lightWeight
    rw [actualEdgeWeight_of_adj sampleGraph sampleWeight edge, weight, cutoffValue]
    exact ite_eq_left tiny
  have lower : (1/128 : ℝ≥0) ≤ outgoingLightLoss sampleGraph sampleWeight (originalLightCutoff 5 2) :=
    value ▸ admitted
  rw [total, sampleUniformDropped]
  intro budget
  have scale : 1-outgoingLightLoss sampleGraph sampleWeight (originalLightCutoff 5 2) ≤ 127/128 := by
    have bound := tsub_le_tsub_left lower (1 : ℝ≥0)
    have eq : (1 : ℝ≥0)-1/128 = 127/128 := by
      apply (tsub_eq_iff_eq_add_of_le (show (1:ℝ≥0)/128 ≤ 1 by
        exact_mod_cast (show (1:ℝ)/128 ≤ 1 by norm_num))).mpr
      norm_num
    exact bound.trans_eq eq
  have contra : (9/8 : ℝ≥0) ≤ (127/128)*(9/8)+(1/128) :=
    budget.trans (add_le_add (mul_le_mul_of_nonneg_right scale
      (show 0 ≤ (9/8 : ℝ≥0) from bot_le)) le_rfl)
  exact (not_le_of_gt (by exact_mod_cast
    (show (127:ℝ)/128*(9/8)+1/128 < 9/8 by norm_num))) contra

end
end DirectedFlowCutGap.ExactFlowCutGap
