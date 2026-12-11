import DirectedFlowCutGap.ExactSmallEdgeFactors
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

/-! At any fixed budget and vertex count the exact integer edge factor can
increase by at most one on a sufficiently short interval to the right. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators Topology
open Filter

noncomputable section

private theorem factor_of_same_edges {n : ℕ} (G : Digraph (Fin n)) {p q : Fin n × Fin n → ℝ≥0}
    (same : ∀ e ∈ graphEdges G, p e = q e) {α : ℝ} (factor : HasEdgeRoundingFactor G p α) :
    HasEdgeRoundingFactor G q α := by
  have demands : edgeThresholdDemands G p = edgeThresholdDemands G q := by
    ext ⟨s,t⟩
    change (1 : ℝ≥0∞) ≤ edgeDistance G p s t ↔ (1 : ℝ≥0∞) ≤ edgeDistance G q s t
    rw [edgeDistance_congr_on_edges G s t (fun a b ha => same (a,b) ((mem_graphEdges G _).mpr ha))]
  have weighted (c : Fin n × Fin n → ℝ≥0) : weightedEdgeCost G c p = weightedEdgeCost G c q := by
    unfold weightedEdgeCost
    exact Finset.sum_congr rfl fun e actual => congrArg (c e * ·) (same e actual)
  refine ⟨factor.nonneg, fun c => ?_⟩
  rw [← demands, ← weighted]
  exact factor.round c

private theorem eventually_demands_subset {n : ℕ} (G : Digraph (Fin n))
    {v : ℕ → Fin n × Fin n → ℝ≥0} {w : Fin n × Fin n → ℝ≥0} (converges : Tendsto v atTop (𝓝 w)) :
    ∀ᶠ i in atTop, edgeThresholdDemands G (v i) ⊆ edgeThresholdDemands G w := by
  apply eventually_all.mpr
  rintro ⟨s,t⟩
  by_cases target : (s,t) ∈ edgeThresholdDemands G w
  · exact Filter.Eventually.of_forall fun _ _ => target
  · classical
    simp only [edgeThresholdDemands,Set.mem_ofPred_eq,← ENNReal.coe_one,coe_le_edgeDistance_iff] at target
    push Not at target
    obtain ⟨path, short⟩ := target
    have path_limit : Tendsto (fun i => path.edgeWeight (v i)) atTop (𝓝 (path.edgeWeight w)) := by
      simpa only [SimplePath.edgeWeight] using tendsto_finsetSum path.edges
        (fun e _ => (tendsto_pi_nhds.mp converges) e)
    filter_upwards [path_limit.eventually_lt_const short] with i below demanded
    have long := (coe_le_edgeDistance_iff G (v i) s t 1).mp demanded path
    exact (not_lt_of_ge long below).elim

private theorem eventually_factor_succ {n k : ℕ} (G : Digraph (Fin n))
    {v : ℕ → Fin n × Fin n → ℝ≥0} {w : Fin n × Fin n → ℝ≥0} (converges : Tendsto v atTop (𝓝 w))
    (known : HasEdgeRoundingFactor G w (k : ℝ)) :
    ∀ᶠ i in atTop, HasEdgeRoundingFactor G (v i) ((k+1 : ℕ) : ℝ) := by
  have coordinate : ∀ᶠ i in atTop, ∀ e, (k : ℝ≥0)*w e ≤ ((k+1 : ℕ) : ℝ≥0)*v i e := by
    apply eventually_all.mpr
    intro e
    by_cases zero : w e = 0
    · exact Filter.Eventually.of_forall fun _ => by rw [zero,mul_zero]; exact bot_le
    · have strict : (k : ℝ≥0)*w e < ((k+1 : ℕ) : ℝ≥0)*w e :=
        mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) (bot_lt_iff_ne_bot.mpr zero)
      have scalar := (tendsto_pi_nhds.mp converges e).const_mul ((k+1 : ℕ) : ℝ≥0)
      exact (scalar.eventually_const_lt strict).mono fun _ h => h.le
  filter_upwards [eventually_demands_subset G converges,coordinate] with i demands pointwise
  refine ⟨by positivity, fun c => ?_⟩
  obtain ⟨X,actual,valid,cost⟩ := known.round c
  refine ⟨X,actual,fun s t demand => valid s t (demands demand),cost.trans ?_⟩
  have compared : (k : ℝ≥0)*weightedEdgeCost G c w ≤ ((k+1 : ℕ) : ℝ≥0)*weightedEdgeCost G c (v i) := by
    unfold weightedEdgeCost
    simp only [Finset.mul_sum,← mul_left_comm (c _)]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (pointwise e) bot_le
  exact_mod_cast compared

private theorem fixed_graph_radius {n : ℕ} (vertices : 0 < n) (W : ℝ≥0) (G : Digraph (Fin n)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ w : Fin n × Fin n → ℝ≥0, totalEdgeWeight G w ≤ W+δ →
      HasEdgeRoundingFactor G w ((efg n W+1 : ℕ) : ℝ) := by
  classical
  by_contra! failure
  let eps (i : ℕ) : ℝ≥0 := 1 / ((i : ℝ≥0)+1)
  have eps_positive (i : ℕ) : 0 < eps i := by dsimp only [eps]; positivity
  have eps_one (i : ℕ) : eps i ≤ 1 := by
    dsimp only [eps]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left bot_le)
  choose bad budget no_factor using fun i => failure (eps i) (eps_positive i)
  let v (i : ℕ) : Fin n × Fin n → ℝ≥0 := actualEdgeWeight G (bad i)
  have on_edges (i : ℕ) (e : Fin n × Fin n) (actual : e ∈ graphEdges G) : v i e = bad i e :=
    actualEdgeWeight_of_adj G _ ((mem_graphEdges G e).mp actual)
  have total_same (i : ℕ) : totalEdgeWeight G (v i) = totalEdgeWeight G (bad i) := by
    unfold totalEdgeWeight
    exact Finset.sum_congr rfl (on_edges i)
  have in_box (i : ℕ) : v i ∈ Set.Icc (fun _ => (0 : ℝ≥0)) (fun _ => W+1) := by
    refine ⟨fun _ => bot_le,fun e => ?_⟩
    by_cases actual : e ∈ graphEdges G
    · rw [on_edges i e actual]
      exact (Finset.single_le_sum (fun _ _ => bot_le) actual).trans
        ((budget i).trans (add_le_add_right (eps_one i) W))
    · rw [show v i e = 0 from actualEdgeWeight_of_not_adj G _ (fun adj => actual ((mem_graphEdges G e).mpr adj))]
      exact bot_le
  obtain ⟨w,_,φ,increasing,converges⟩ := isCompact_Icc.tendsto_subseq in_box
  have limits (e : Fin n × Fin n) : Tendsto (fun i => v (φ i) e) atTop (𝓝 (w e)) :=
    (tendsto_pi_nhds.mp converges) e
  have sum_limit : Tendsto (fun i => totalEdgeWeight G (v (φ i))) atTop (𝓝 (totalEdgeWeight G w)) := by
    simpa only [totalEdgeWeight] using tendsto_finsetSum (graphEdges G) (fun e _ => limits e)
  have eps_limit : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cap_limit : Tendsto (fun i => W+eps (φ i)) atTop (𝓝 W) := by
    simpa only [Function.comp_apply,add_zero] using (eps_limit.comp increasing.tendsto_atTop).const_add W
  have bound : totalEdgeWeight G w ≤ W := le_of_tendsto_of_tendsto sum_limit cap_limit
    (Filter.Eventually.of_forall fun i => (total_same (φ i)).trans_le (budget (φ i)))
  have rounded := eventually_factor_succ G converges (efg_round_atMost vertices G w bound)
  obtain ⟨i,works⟩ := rounded.exists
  exact no_factor (φ i) (factor_of_same_edges G (on_edges (φ i)) works)

/-- This radius may depend on the budget and on the vertex count. -/
theorem efg_right_stable_succ {n : ℕ} (vertices : 0 < n) (W : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ U ≤ W+δ, efg n U ≤ efg n W+1 := by
  classical
  choose δ positive at_most using fixed_graph_radius vertices W
  obtain ⟨G,_,minimal⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ G, positive G, fun U cap => efg_le (fun H w total => ?_)⟩
  apply at_most H w
  rw [total]
  exact cap.trans (add_le_add_right (minimal H (Finset.mem_univ H)) W)

end

end DirectedFlowCutGap.ExactFlowCutGap
