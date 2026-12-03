import DirectedFlowCutGap.WeakDecompositionLightBudget
import DirectedFlowCutGap.ExactEdgeFactorBoundaries
import DirectedFlowCutGap.ExactSmallEdgeFactors

namespace DirectedFlowCutGap.ExactFlowCutGap
open WeakDecomposition
open scoped NNReal BigOperators
noncomputable section

def tailBudgetDenseGraph : Digraph (Fin 4) := ⟨fun u v => u ≠ v⟩

def tailBudgetDenseWeight (e : Fin 4 × Fin 4) : ℝ≥0 :=
  if e.1 = e.2 then 0 else if e = (0,1) then 1/128 else 1/2

private theorem denseActual (e : Fin 4 × Fin 4) :
    actualEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight e = tailBudgetDenseWeight e := by
  by_cases diagonal : e.1 = e.2 <;> simp [actualEdgeWeight, tailBudgetDenseGraph, tailBudgetDenseWeight, diagonal]

private theorem denseClipped : (fun e => min 1 (tailBudgetDenseWeight e)) = tailBudgetDenseWeight := by
  funext e
  apply min_eq_right
  unfold tailBudgetDenseWeight
  split
  · exact zero_le
  split
  · exact_mod_cast (show (1:ℝ)/128 ≤ 1 by norm_num)
  · exact_mod_cast (show (1:ℝ)/2 ≤ 1 by norm_num)

private theorem denseTotal : totalEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight = 705/128 := by
  apply NNReal.coe_injective
  rw [← sum_actualEdgeWeight]
  simp only [denseActual, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ, tailBudgetDenseWeight]

private theorem denseLightCount (u : Fin 4) :
    (Finset.univ.filter fun v : Fin 4 =>
      let actual := actualEdgeWeight tailBudgetDenseGraph (fun e => min 1 (tailBudgetDenseWeight e)) (u,v)
      0 < actual ∧ actual ≤ 1/4).card ≤ 1 := by
  classical
  rw [denseClipped]
  refine (Finset.card_le_card (t := {(1 : Fin 4)}) ?_).trans_eq (Finset.card_singleton _)
  intro v included
  have positive := (Finset.mem_filter.mp included).2.1
  have small := (Finset.mem_filter.mp included).2.2
  rw [denseActual] at positive small
  by_contra different
  have neq : (u,v) ≠ (0,1) := by
    intro eq
    exact different (Finset.mem_singleton.mpr (congrArg Prod.snd eq))
  by_cases diagonal : u=v
  · simp [tailBudgetDenseWeight, diagonal] at positive
  · have large : (1/2 : ℝ≥0) > 1/4 := by
      exact_mod_cast (show (1:ℝ)/2 > 1/4 by norm_num)
    exact (not_le_of_gt large) (by simpa [tailBudgetDenseWeight, diagonal, neq] using small)

theorem dense_tail_budget_obstruction :
    ¬ ∃ cutoff, TailBudgetCertificate tailBudgetDenseGraph tailBudgetDenseWeight
      (originalLightCutoff 4 (efg 4 (totalEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight))) cutoff := by
  let W := totalEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight
  have above : (1:ℝ≥0) < W := by
    change (1:ℝ≥0) < totalEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight
    rw [denseTotal]
    exact_mod_cast (show (1:ℝ) < 705/128 by norm_num)
  apply no_tailBudgetCertificate_of_small_light_rows (bound := 1) _ _ _
    (by rw [denseClipped]) (by simpa using above) denseLightCount
  refine ⟨(0,1), ?_, ?_⟩
  · rw [denseClipped, denseActual]
    norm_num [tailBudgetDenseWeight]
  · rw [denseClipped, denseActual]
    simp only [tailBudgetDenseWeight, show (0:Fin 4) ≠ 1 by decide, ite_false, ite_true]
    have positive := efg_pos_of_big_budget (by decide : 2 ≤ 4) above.le
    have cap : (efg 4 W : ℝ≥0) ≤ 3 := by
      exact_mod_cast (efg_le_path_length 4 W : efg 4 W ≤ 3)
    have divisor : (4*(efg 4 W : ℝ≥0)*4) ≤ 48 := by
      calc
        _ ≤ 4*(3:ℝ≥0)*4 := by gcongr
        _ = _ := by norm_num
    have divisorPos : 0 < 4*(efg 4 W : ℝ≥0)*4 := by
      have factorPos : (0:ℝ≥0) < efg 4 W := by exact_mod_cast positive
      positivity
    have invBound : (48 : ℝ≥0)⁻¹ ≤ (4*(efg 4 W : ℝ≥0)*4)⁻¹ :=
      (inv_le_inv₀ (by norm_num) divisorPos).mpr divisor
    have tiny : (1/128 : ℝ≥0) ≤ (48 : ℝ≥0)⁻¹ := by
      exact_mod_cast (show (1:ℝ)/128 ≤ (48:ℝ)⁻¹ by norm_num)
    exact tiny.trans invBound

/-- The dense obstruction for tail rescaling still has a deterministic
original-demand cut with the factor-two marginal allowance. -/
theorem dense_tail_budget_single_cut :
    ∃ X : Finset (Fin 4 × Fin 4), X ⊆ graphEdges tailBudgetDenseGraph ∧
      IsIntegralEdgeCut tailBudgetDenseGraph X
        (edgeThresholdDemands tailBudgetDenseGraph tailBudgetDenseWeight) ∧
      ∀ e ∈ X, (1 : ℝ) ≤ 2 * (efg 4 (totalEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight) : ℝ) *
        (tailBudgetDenseWeight e : ℝ) := by
  classical
  let X := (graphEdges tailBudgetDenseGraph).filter fun e => e ≠ (0,1)
  refine ⟨X, Finset.filter_subset .., ?_, ?_⟩
  · intro s t demand p
    by_contra missing
    have onlyTiny : p.edges ⊆ {(0,1)} := by
      intro e inPath
      by_contra different
      have arc : e ∈ graphEdges tailBudgetDenseGraph :=
        (mem_graphEdges _ _).mpr (p.edge_adj inPath)
      exact missing ⟨e, inPath, Finset.mem_filter.mpr ⟨arc, fun eq =>
        different (Finset.mem_singleton.mpr eq)⟩⟩
    have tinyMass : p.edgeWeight tailBudgetDenseWeight ≤ tailBudgetDenseWeight (0,1) := by
      unfold SimplePath.edgeWeight
      calc
        _ ≤ ∑ e ∈ {(0,1)}, tailBudgetDenseWeight e := Finset.sum_le_sum_of_subset onlyTiny
        _ = _ := Finset.sum_singleton ..
    have req := (isFractionalEdgeCut_iff _ _ _).mp
      (isFractionalEdgeCut_thresholdDemands tailBudgetDenseGraph tailBudgetDenseWeight) s t demand p
    have small : tailBudgetDenseWeight (0,1) < 1 := by
      norm_num [tailBudgetDenseWeight]
    exact (not_le_of_gt small) (req.trans tinyMass)
  · intro e used
    obtain ⟨arc, notTiny⟩ := Finset.mem_filter.mp used
    have offDiagonal : e.1 ≠ e.2 := (mem_graphEdges _ _).mp arc
    have weight : tailBudgetDenseWeight e = 1/2 := by
      simp [tailBudgetDenseWeight, offDiagonal, notTiny]
    have large : 1 ≤ totalEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight := by
      rw [denseTotal]
      exact_mod_cast (show (1:ℝ) ≤ 705/128 by norm_num)
    have factor : 1 ≤ efg 4 (totalEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight) :=
      efg_pos_of_big_budget (by decide : 2 ≤ 4) large
    have realFactor : (1 : ℝ) ≤ (efg 4 (totalEdgeWeight tailBudgetDenseGraph tailBudgetDenseWeight) : ℝ) :=
      by exact_mod_cast factor
    rw [weight]
    push_cast
    linarith

end
end DirectedFlowCutGap.ExactFlowCutGap
