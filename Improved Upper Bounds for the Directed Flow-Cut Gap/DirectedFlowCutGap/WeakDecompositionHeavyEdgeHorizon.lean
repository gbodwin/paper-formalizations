import DirectedFlowCutGap.WeakDecompositionWeightScaledHorizon
import DirectedFlowCutGap.WeakDecompositionCriticalBudgets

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

private theorem restore_heavy_edges {n T : Nat} (positive : 0 < T)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (loss : ℝ)
    (Y : Fin T → Finset (Fin n × Fin n))
    (ok : let H := edgeDeletedGraph G (heavyEdges G w loss)
      ∀ i, Y i ⊆ graphEdges H ∧ IsIntegralEdgeCut H (Y i) (edgeThresholdDemands H w))
    (marginal : ∀ e, ((Finset.univ.filter fun i => e ∈ Y i).card : ℝ)/(T : ℝ) ≤ loss*(w e : ℝ)) :
    let X := fun i => Y i ∪ heavyEdges G w loss
    (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
    ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ loss*(w e : ℝ) := by
  classical
  let heavy := heavyEdges G w loss
  let H := edgeDeletedGraph G heavy
  have residual_subset : graphEdges H ⊆ graphEdges G := by
    intro e present
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨Finset.union_subset ((ok i).1.trans residual_subset)
      (fun e present => ((mem_heavyEdges G w loss e).mp present).1),?_⟩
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
      obtain ⟨e,onPath,selected⟩ := (ok i).2 s t stillFar (p.liftEdgeAvoiding heavy avoids)
      exact ⟨e,onPath,Finset.mem_union_left _ selected⟩
  · intro e
    by_cases removed : e ∈ heavy
    · have count : (Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ heavy).card ≤ T :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      have unit : ((Finset.univ.filter fun i : Fin T => e ∈ Y i ∪ heavy).card : ℝ)/(T : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr positive)).mpr (by exact_mod_cast count)
      exact unit.trans ((mem_heavyEdges G w loss e).mp removed).2
    · change e ∉ heavyEdges G w loss at removed
      simp only [Finset.mem_union,removed,or_false]
      exact marginal e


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
  have cost (e : Fin n × Fin n) :
      ((Finset.univ.filter fun i : Fin T => e ∈ Y i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) :=
    (marginal e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left factor_le (by norm_num)) (w e).coe_nonneg)
  obtain ⟨lifted, paid⟩ := restore_heavy_edges positive G w (16*α) Y valid cost
  exact ⟨T, horizon, positive, fun i => Y i ∪ heavy, lifted, paid⟩

/-- If the paid heavy edges free enough budget for the scaled residual,
the original factor controls a near-linear uniform family. The required
freed weight is the original total divided by the precision plus one. -/
theorem edge_uniform_factor_scaled_after_deleting_heavy {n multiplier : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    (remaining : let W := totalEdgeWeight G w
      let a := efg n W
      let H := edgeDeletedGraph G (heavyEdges G w (8*(a : ℝ)))
      totalEdgeWeight H w ≤ W / budgetScale (a*multiplier)) :
    let W := totalEdgeWeight G w
    let a := efg n W
    ∃ T ≤ factorScaledEdgeHorizon n multiplier W, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 8*(a : ℝ)*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a := efg n W
  let k := a * multiplier
  let heavy := heavyEdges G w (8*(a : ℝ))
  let H := edgeDeletedGraph G heavy
  let U := totalEdgeWeight H w
  let T := factorScaledEdgeHorizon n multiplier U
  have hn : 0 < n := by omega
  have active : 0 < a := efg_pos_of_big_budget vertices unit
  have kPos : 0 < k := Nat.mul_pos active positive
  have scalePos : 0 < budgetScale k := by
    have kReal : 0 < (k : ℝ≥0) := by exact_mod_cast kPos
    unfold budgetScale
    positivity
  have processedBudget : totalEdgeWeight H (budgetReweight k w) ≤ W := by
    have scaled : U * budgetScale k ≤ W := (le_div_iff₀ scalePos).mp remaining
    exact (budgetReweight_total k H w).trans (by rwa [mul_comm])
  have oracle : HasEdgeRoundingFactor H (budgetReweight k w) (a : ℝ) :=
    efg_round_atMost hn H (budgetReweight k w) processedBudget
  have bounded : a ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
  obtain ⟨Y, valid, marginal⟩ := edge_uniform_of_certified_factor_scale hn positive active bounded le_rfl H w oracle
  have residual : U ≤ W := by
    apply Finset.sum_le_sum_of_subset
    intro e present
    exact (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp present).1
  have nonempty : 0 < T := factorScaledEdgeHorizon_pos n multiplier U
  obtain ⟨lifted, liftedMarginal⟩ := restore_heavy_edges nonempty G w (8*(a : ℝ)) Y valid marginal
  exact ⟨T, factorScaledEdgeHorizon_mono hn positive residual, nonempty, fun i => Y i ∪ heavy,
    lifted, liftedMarginal⟩

/-- It suffices for the paid heavy edges to carry this fraction of the
original total. Every one of them can appear in every member of the family. -/
theorem edge_uniform_factor_scaled_of_paid_weight {n multiplier : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    (paidWeight : let W := totalEdgeWeight G w
      let a := efg n W
      W / (((a*multiplier : Nat) : ℝ≥0)+1) ≤ ∑ e ∈ heavyEdges G w (8*(a : ℝ)), w e) :
    let W := totalEdgeWeight G w
    let a := efg n W
    ∃ T ≤ factorScaledEdgeHorizon n multiplier W, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 8*(a : ℝ)*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let a := efg n W
  let k := a * multiplier
  let heavy := heavyEdges G w (8*(a : ℝ))
  let H := edgeDeletedGraph G heavy
  have kPos : 0 < k := Nat.mul_pos (efg_pos_of_big_budget vertices unit) positive
  have deleted : graphEdges H = (graphEdges G).filter (fun e => e ∉ heavy) := by
    ext e
    rw [Finset.mem_filter, mem_graphEdges, mem_graphEdges]
    rfl
  have paid : (graphEdges G).filter (fun e => e ∈ heavy) = heavy := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun present => ⟨((mem_heavyEdges G w (8*(a : ℝ)) e).mp present).1, present⟩⟩
  have mass : (∑ e ∈ heavy, w e) + totalEdgeWeight H w = W := by
    change _ + (∑ e ∈ graphEdges H, w e) = ∑ e ∈ graphEdges G, w e
    rw [deleted]
    have partition := Finset.sum_filter_add_sum_filter_not (graphEdges G) (fun e => e ∈ heavy) w
    rwa [paid] at partition
  have massR := congrArg ((↑) : ℝ≥0 → ℝ) mass
  rw [NNReal.coe_add] at massR
  have paidR : (W : ℝ) / ((k : ℝ)+1) ≤ ((∑ e ∈ heavy, w e : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      NNReal.coe_le_coe.mpr paidWeight
  apply edge_uniform_factor_scaled_after_deleting_heavy vertices positive G w unit
  apply NNReal.coe_le_coe.mp
  change (totalEdgeWeight H w : ℝ) ≤ ((W / budgetScale k : ℝ≥0) : ℝ)
  linarith [budgetScale_gap kPos W]

end
end DirectedFlowCutGap.ExactFlowCutGap
