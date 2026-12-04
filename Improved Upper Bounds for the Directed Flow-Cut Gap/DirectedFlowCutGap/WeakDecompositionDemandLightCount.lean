import DirectedFlowCutGap.WeakDecompositionLightBudget

/-! Control the deleted length by the number of light arcs on paths for
the original threshold demands. -/

namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section

open scoped NNReal ENNReal BigOperators
open WeakDecomposition
attribute [local instance] Classical.propDecidable

/-- A simple path with at most `j` positive light arcs loses at most `j*d`
when arcs of weight at most `d` are dropped. -/
theorem light_path_weight_le {n j : ℕ} {G : Digraph (Fin n)} {s t : Fin n}
    (p : SimplePath G s t) (w : Fin n × Fin n → ℝ≥0) (d : ℝ≥0)
    (count : (p.edges.filter fun e => 0 < lightWeight G w d e).card ≤ j) :
    p.edgeWeight (lightWeight G w d) ≤ (j : ℝ≥0) * d := by
  classical
  let light := p.edges.filter fun e => 0 < lightWeight G w d e
  have same : (∑ e ∈ light, lightWeight G w d e) = p.edgeWeight (lightWeight G w d) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e inPath outside
    exact le_antisymm (le_of_not_gt fun positive => outside (Finset.mem_filter.mpr ⟨inPath, positive⟩))
      zero_le
  rw [← same]
  calc
    _ ≤ ∑ _e ∈ light, d := Finset.sum_le_sum fun e _ => by
      unfold lightWeight
      dsimp only
      split
      · assumption
      · exact zero_le
    _ = (light.card : ℝ≥0) * d := by simp [nsmul_eq_mul]
    _ ≤ (j : ℝ≥0) * d := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) zero_le

private theorem light_weight_mass {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (d : ℝ≥0) :
    ((∑ e, lightWeight G w d e : ℝ≥0) : ℝ) = smallEdgeMass G w (d : ℝ) := by
  classical
  push_cast
  rw [smallEdgeMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases small : actualEdgeWeight G w e ≤ d
  · simp [lightWeight, small, NNReal.coe_le_coe.mpr small]
  · simp [lightWeight, small]

set_option maxHeartbeats 1400000 in
/-- The original-budget horizon is available if every simple path for an original
threshold demand meets at most `j` positive light arcs and the clipped total
weight times `j` is at most `k`. The coefficient uses the original exact gap. -/
theorem edge_uniform_of_demand_light_count_at_scale {n k j : ℕ}
    (hn : 0 < n) (nk : n ≤ k) (jk : j ≤ k) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0)
    (size : (j : ℝ≥0) * totalEdgeWeight G (fun e => min 1 (w e)) ≤ k)
    (count :
      let d := originalLightCutoff k (efg n (totalEdgeWeight G w))
      ∀ s t, (s,t) ∈ edgeThresholdDemands G w → ∀ p : SimplePath G s t,
        (p.edges.filter fun e => 0 < lightWeight G (fun e => min 1 (w e)) d e).card ≤ j) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 16 * α * (w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let factor := efg n W
  let α : ℝ := factor
  let horizon := smallMassHorizon n k W α
  let capped (e : Fin n × Fin n) := min 1 (w e)
  let C := totalEdgeWeight G capped
  have C_le : C ≤ W := Finset.sum_le_sum fun _ _ => min_le_right _ _
  have hk := hn.trans_le nk
  have bound := efg_bound n W
  by_cases hz : factor = 0
  · obtain ⟨Y, ok, cost⟩ := (bound G w rfl).real_cost_round (fun _ => 1) (fun _ => zero_le_one)
    have zero_card : (Y.card : ℝ) ≤ 0 := by simpa [← show factor = efg n W from rfl, hz] using cost
    have empty : Y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (by exact_mod_cast zero_card))
    subst Y
    refine ⟨1, show 1 ≤ horizon from Nat.zero_lt_succ _, Nat.one_pos, fun _ => ∅, fun _ => ok, ?_⟩
    intro e
    have nonneg : 0 ≤ 16 * (efg n (totalEdgeWeight G w) : ℝ) * (w e : ℝ) := by positivity
    simpa using nonneg
  have positive : 0 < factor := Nat.pos_of_ne_zero hz
  have apos : 0 < α := by
    change (0 : ℝ) < (factor : ℝ)
    exact_mod_cast positive
  let d := originalLightCutoff k factor
  have d_expr : (d : ℝ) = (4 * α * (k : ℝ))⁻¹ := by simp [d, originalLightCutoff, α]
  by_cases small : α * smallEdgeMass G capped (d : ℝ) ≤ 1/4
  · rw [d_expr] at small
    obtain ⟨X, ok, freq⟩ := edge_family_of_small_mass_atMost G capped α k W C_le
      (Fintype.card_fin n) hn hk apos (efg_round_atMost hn G capped C_le) small
    refine ⟨horizon, le_rfl, Nat.zero_lt_succ _, X, ?_, ?_⟩
    · intro i
      refine ⟨(ok i).1, fun s t demand => (ok i).2 s t ?_⟩
      exact (coe_le_edgeDistance_iff G capped s t 1).mpr fun p =>
        one_le_clamped_path p w ((coe_le_edgeDistance_iff G w s t 1).mp demand p)
    · intro e
      have clipped : (capped e : ℝ) ≤ w e := NNReal.coe_le_coe.mpr (min_le_right _ _)
      calc
        _ ≤ 8 * α * (capped e : ℝ) := freq e
        _ ≤ 8 * α * (w e : ℝ) := mul_le_mul_of_nonneg_left clipped (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg apos.le (w e).coe_nonneg]
  let loss := (j : ℝ≥0) * d
  have cap := originalLightCutoff_bounds jk hk positive
  have loss_le : loss ≤ 1/4 := by
    apply NNReal.coe_le_coe.mp
    simpa [loss, d] using cap.2
  have M_gt : (k : ℝ) * (d : ℝ) < smallEdgeMass G capped (d : ℝ) := by
    by_contra! within
    apply small
    exact (mul_le_mul_of_nonneg_left within apos.le).trans_eq cap.1
  have C_loss : (C : ℝ) * (loss : ℝ) ≤ (k : ℝ) * (d : ℝ) := by
    have size_real : (j : ℝ) * (C : ℝ) ≤ k := by exact_mod_cast size
    simpa only [loss, NNReal.coe_mul, NNReal.coe_natCast, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right size_real d.coe_nonneg
  apply edge_uniform_of_path_light_budget_at_scale hn nk G w positive (fun _ => d)
    (fun _ => le_rfl) loss loss_le
  · intro s t demand p
    exact light_path_weight_le p capped d (count s t demand p)
  · change C ≤ (1-loss)*W + ∑ e, lightWeight G capped d e
    apply NNReal.coe_le_coe.mp
    have quarter : (1/4 : ℝ≥0) ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      push_cast
      norm_num
    have l1 := loss_le.trans quarter
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub l1, NNReal.coe_one, light_weight_mass]
    calc
      (C : ℝ) ≤ (1-(loss : ℝ))*(C : ℝ) + smallEdgeMass G capped (d : ℝ) := by
        linarith [C_loss.trans M_gt.le]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr C_le)
        (sub_nonneg.mpr (by exact_mod_cast l1))) le_rfl

/-- A vertex rank that rises on each positive light arc and never decreases on
any arc certifies the light-arc count by the rank difference of the endpoints. -/
theorem demand_light_count_le_rank_gap {n : ℕ} {G : Digraph (Fin n)} {s t : Fin n}
    (p : SimplePath G s t) (w : Fin n × Fin n → ℝ≥0) (d : ℝ≥0)
    (rank : Fin n → ℕ)
    (step : ∀ e ∈ graphEdges G, rank e.1 ≤ rank e.2 ∧
      (0 < lightWeight G w d e → rank e.1 < rank e.2)) :
    (p.edges.filter fun e => 0 < lightWeight G w d e).card + rank s ≤ rank t := by
  classical
  let indicator (e : Fin n × Fin n) : ℝ≥0 := if 0 < lightWeight G w d e then 1 else 0
  have path_sum : p.edgeWeight indicator =
      ((p.edges.filter fun e => 0 < lightWeight G w d e).card : ℝ≥0) := by
    rw [SimplePath.edgeWeight, show (∑ e ∈ p.edges, indicator e) =
      ∑ _e ∈ p.edges.filter (fun e => 0 < lightWeight G w d e), (1 : ℝ≥0) from
        (Finset.sum_filter ..).symm]
    simp
  have local_step (i : Fin p.edgeLength) : (indicator (p.edgeAt i) : ℝ) ≤
      (rank (p.vertex i.succ) : ℝ) - (rank (p.vertex i.castSucc) : ℝ) := by
    have advance := step (p.edgeAt i) ((mem_graphEdges G _).mpr (p.adjacent i))
    apply le_sub_iff_add_le.mpr
    by_cases light : 0 < lightWeight G w d (p.edgeAt i)
    · simp only [indicator, light, ite_true, NNReal.coe_one]
      have bumped : rank (p.vertex i.castSucc) + 1 ≤ rank (p.vertex i.succ) :=
        Nat.succ_le_of_lt (advance.2 light)
      have advance_real : (rank (p.vertex i.castSucc) : ℝ) + 1 ≤ rank (p.vertex i.succ) := by
        exact_mod_cast bumped
      linarith
    · simp only [indicator, light, ite_false, NNReal.coe_zero, zero_add]
      have flat : rank (p.vertex i.castSucc) ≤ rank (p.vertex i.succ) := advance.1
      exact_mod_cast flat
  have span : (∑ i : Fin p.edgeLength, (indicator (p.edgeAt i) : ℝ)) ≤
      ∑ i : Fin p.edgeLength, ((rank (p.vertex i.succ) : ℝ) - (rank (p.vertex i.castSucc) : ℝ)) :=
    Finset.sum_le_sum fun i _ => local_step i
  rw [Finset.sum_sub_distrib, ← NNReal.coe_sum, ← p.edgeWeight_eq_sum, path_sum, NNReal.coe_natCast] at span
  have head := Fin.sum_univ_succ (fun i : Fin (p.edgeLength+1) => (rank (p.vertex i) : ℝ))
  have tail := Fin.sum_univ_castSucc (fun i : Fin (p.edgeLength+1) => (rank (p.vertex i) : ℝ))
  simp only [p.source_eq, p.target_eq] at head tail
  exact_mod_cast (show ((p.edges.filter fun e => 0 < lightWeight G w d e).card : ℝ) + rank s ≤ rank t by linarith)

set_option maxHeartbeats 1000000 in
/-- A local edge test and a bound on endpoint ranks suffice for the short
uniform cut family with the original weight budget and exact factor. -/
theorem edge_uniform_of_light_rank_at_scale {n k j : ℕ}
    (hn : 0 < n) (nk : n ≤ k) (jk : j ≤ k) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (rank : Fin n → ℕ)
    (size : (j : ℝ≥0) * totalEdgeWeight G (fun e => min 1 (w e)) ≤ k)
    (step :
      let d := originalLightCutoff k (efg n (totalEdgeWeight G w))
      ∀ e ∈ graphEdges G,
        rank e.1 ≤ rank e.2 ∧
          (0 < lightWeight G (fun a => min 1 (w a)) d e → rank e.1 < rank e.2))
    (span : ∀ s t, (s,t) ∈ edgeThresholdDemands G w → rank t ≤ rank s + j) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 16 * α * (w e : ℝ) := by
  apply edge_uniform_of_demand_light_count_at_scale hn nk jk G w size
  dsimp only
  intro s t demand p
  have length := demand_light_count_le_rank_gap p _ _ rank step
  have endpoints := span s t demand
  omega

end

end DirectedFlowCutGap.ExactFlowCutGap
