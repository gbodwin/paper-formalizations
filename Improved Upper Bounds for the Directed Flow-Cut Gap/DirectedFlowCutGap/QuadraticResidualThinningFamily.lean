import DirectedFlowCutGap.CappedResidualThinningFamily

/-! Once paid arcs are removed, the capped weight test reduces to a
quadratic sum, with every retained share bounded uniformly. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

private theorem reweight_le_twice {n k : Nat} (positive : 0 < k)
    (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) :
    budgetReweight k w e ≤ 2 * w e := by
  unfold budgetReweight
  split
  · exact zero_le
  · apply mul_le_mul_of_nonneg_right _ (zero_le : 0 ≤ w e)
    have kPos : (0 : ℝ≥0) < k := by exact_mod_cast positive
    have kOne : (1 : ℝ≥0) ≤ k := by exact_mod_cast positive
    rw [budgetScale, div_le_iff₀ kPos, two_mul]
    exact add_le_add_right kOne _

private theorem retained_share {n multiplier : Nat} (vertices : 2 ≤ n)
    (positive : 0 < multiplier) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (one : 1 ≤ totalEdgeWeight G w) {e : Fin n × Fin n}
    (present : e ∈ graphEdges (tunedDemandResidual G w)) :
    let a := efg n (totalEdgeWeight G w)
    let q := budgetReweight (a * multiplier) w
    2 * (a : ℝ) * (q e : ℝ) ≤ 1 / 10 := by
  let a := efg n (totalEdgeWeight G w)
  let q := budgetReweight (a * multiplier) w
  let paid := heavyEdges G w (40 * (a : ℝ))
  have edge := (mem_graphEdges (tunedDemandResidual G w) e).mp present
  change (G.Adj e.1 e.2 ∧ e ∉ paid) ∧ _ at edge
  have light : 40 * (a : ℝ) * (w e : ℝ) < 1 := by
    by_contra! enough
    exact edge.1.2 ((mem_heavyEdges G w (40 * (a : ℝ)) e).mpr
      ⟨(mem_graphEdges G e).mpr edge.1.1, enough⟩)
  have aPos := efg_pos_of_big_budget vertices one
  have qBound : (q e : ℝ) ≤ 2 * (w e : ℝ) := by
    exact_mod_cast reweight_le_twice (Nat.mul_pos aPos positive) w e
  have multiplied := mul_le_mul_of_nonneg_left qBound (by positivity : (0 : ℝ) ≤ 2 * (a : ℝ))
  change 2 * (a : ℝ) * (q e : ℝ) ≤ 1 / 10
  nlinarith

theorem edge_uniform_tuned_retained_of_quadratic_mass {n multiplier : Nat}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (one : 1 ≤ totalEdgeWeight G w)
    (affordable : let W := totalEdgeWeight G w
      let a := efg n W
      let H := tunedDemandResidual G w
      let q := budgetReweight (a * multiplier) w
      let U := totalEdgeWeight H q
      let heaviest := (graphEdges H).sup q
      W < U → (U : ℝ) - (W : ℝ) + (heaviest : ℝ) ≤
        2 * (a : ℝ) * (∑ e ∈ graphEdges H, (q e : ℝ)^2)) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (efg n W : ℝ) * (w e : ℝ) := by
  let W := totalEdgeWeight G w
  let a := efg n W
  let H := tunedDemandResidual G w
  let q := budgetReweight (a * multiplier) w
  let U := totalEdgeWeight H q
  let heaviest := (graphEdges H).sup q
  have aPos : (0 : ℝ) < (a : ℝ) := by
    exact_mod_cast efg_pos_of_big_budget vertices one
  have share (e : Fin n × Fin n) (present : e ∈ graphEdges H) :
      CappedQuotaThinning.share (2 * (a : ℝ)) (q e : ℝ) =
        2 * (a : ℝ) * (q e : ℝ) := by
    unfold CappedQuotaThinning.share
    exact min_eq_right ((retained_share vertices positive G w one present).trans (by norm_num))
  refine edge_uniform_tuned_retained_of_capped_thinning vertices positive G w
    (cap := 2 * (a : ℝ) * (heaviest : ℝ)) (by positivity) ?_ ?_
  · dsimp only
    intro e present
    rw [share e present]
    have within : q e ≤ heaviest := Finset.le_sup (f := q) present
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast within) (by positivity)
  · dsimp only
    intro excess
    change (U : ℝ) - (W : ℝ) + (2 * (a : ℝ) * (heaviest : ℝ)) / (2 * (a : ℝ)) ≤
      ∑ e ∈ graphEdges H, (q e : ℝ) * CappedQuotaThinning.share (2 * (a : ℝ)) (q e : ℝ)
    have denominator : (2 * (a : ℝ) * (heaviest : ℝ)) / (2 * (a : ℝ)) = (heaviest : ℝ) := by
      field_simp
    rw [denominator]
    refine (affordable excess).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e present
    rw [share e present]
    ring

end DirectedFlowCutGap.ExactFlowCutGap
