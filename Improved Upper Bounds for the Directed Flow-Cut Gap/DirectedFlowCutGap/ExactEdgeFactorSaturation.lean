import DirectedFlowCutGap.ExactEdgeFactorBoundaries
import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! The universal factor stops growing once its budget can assign length one
to every directed non-loop arc. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal BigOperators

private noncomputable def capped {n : ℕ} (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) : ℝ≥0 :=
  if e.1 = e.2 then 0 else min 1 (w e)

private theorem capped_le {n : ℕ} (w : Fin n × Fin n → ℝ≥0) (e : Fin n × Fin n) :
    capped w e ≤ w e := by
  unfold capped
  split
  · exact bot_le
  · exact min_le_right ..

private theorem capped_threshold {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    edgeThresholdDemands G w ⊆ edgeThresholdDemands G (capped w) := by
  rintro ⟨s, t⟩ distant
  apply (coe_le_edgeDistance_iff G (capped w) s t 1).mpr
  intro path
  have long := (coe_le_edgeDistance_iff G w s t 1).mp distant path
  have same : path.edgeWeight (capped w) = path.edgeWeight (fun e => min 1 (w e)) := by
    apply Finset.sum_congr rfl
    intro e member
    exact ite_eq_right (path.edge_ne member)
  rw [same]
  exact one_le_clamped_path path w long

private theorem nonloop_count (n : ℕ) :
    (∑ e : Fin n × Fin n, if e.1 = e.2 then (0 : ℝ≥0) else 1) = ((n*(n-1) : ℕ) : ℝ≥0) := by
  rw [Fintype.sum_prod_type]
  have row (u : Fin n) : (∑ v : Fin n, if u = v then (0 : ℝ≥0) else 1) =
      ((n-1 : ℕ) : ℝ≥0) := by
    calc
      _ = ∑ v ∈ (Finset.univ : Finset (Fin n)).erase u, (1 : ℝ≥0) := by
        rw [show (Finset.univ : Finset (Fin n)).erase u = Finset.univ.filter (fun v => v ≠ u) from by
          ext v
          simp]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases same : u = v
        · subst v
          simp
        · simp [same, Ne.symm same]
      _ = _ := by simp [Finset.card_erase_of_mem]
  simp only [row, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]

private theorem capped_total {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    totalEdgeWeight G (capped w) ≤ ((n*(n-1) : ℕ) : ℝ≥0) := by
  rw [← nonloop_count n]
  unfold totalEdgeWeight
  apply le_trans (Finset.sum_le_sum (g := fun e => if e.1 = e.2 then 0 else 1) ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
  · intro e _
    unfold capped
    split
    · exact le_rfl
    · exact min_le_left ..

theorem efg_saturated (n : ℕ) (W : ℝ≥0) (enough : ((n*(n-1) : ℕ) : ℝ≥0) ≤ W) :
    efg n W = efg n ((n*(n-1) : ℕ) : ℝ≥0) := by
  by_cases nonempty : 0 < n
  · apply le_antisymm _ (efg_mono_weight nonempty enough)
    apply efg_le
    intro G w _
    let q := capped w
    let bound := efg_round_atMost nonempty G q (capped_total G w)
    refine ⟨bound.nonneg, fun c => ?_⟩
    obtain ⟨X, actual, cut, cost⟩ := bound.round c
    refine ⟨X, actual, fun s t demand => cut s t (capped_threshold G w demand), cost.trans ?_⟩
    have smaller : weightedEdgeCost G c q ≤ weightedEdgeCost G c w := by
      unfold weightedEdgeCost
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (capped_le w e) (by positivity)
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr smaller) bound.nonneg
  · have empty : n ≤ 1 := by omega
    rw [efg_zero_of_card_le_one empty, efg_zero_of_card_le_one empty]

theorem efg_eq_capped_budget (n : ℕ) (W : ℝ≥0) :
    efg n W = efg n (min W ((n*(n-1) : ℕ) : ℝ≥0)) := by
  by_cases small : W ≤ ((n*(n-1) : ℕ) : ℝ≥0)
  · rw [min_eq_left small]
  · rw [min_eq_right (le_of_not_ge small)]
    exact efg_saturated n W (le_of_not_ge small)

theorem totalEdgeWeight_le_nonloop_count_mul {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (bound : ℝ≥0)
    (each : ∀ e ∈ graphEdges G, w e ≤ if e.1 = e.2 then 0 else bound) :
    totalEdgeWeight G w ≤ ((n*(n-1) : ℕ) : ℝ≥0)*bound := by
  let cap (e : Fin n × Fin n) := if e.1 = e.2 then 0 else bound
  have sumCap : (∑ e : Fin n × Fin n, cap e) = ((n*(n-1) : ℕ) : ℝ≥0)*bound := by
    rw [← nonloop_count n,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases loop : e.1 = e.2 <;> simp [cap,loop]
  calc
    _ ≤ ∑ e ∈ graphEdges G, cap e := Finset.sum_le_sum each
    _ ≤ ∑ e : Fin n × Fin n, cap e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := sumCap

/-- If the budget times a known factor covers the number of possible
nonloop arcs, the same factor applies at every larger or smaller budget.
Cutting all arcs of weight at least the reciprocal of the factor leaves
a residual instance within the known budget. -/
theorem efg_le_of_budget_mul_bound {n k : ℕ} (hn : 0<n) (positive : 0<k)
    {B : ℝ≥0} (known : efg n B ≤ k)
    (enough : ((n*(n-1) : ℕ) : ℝ≥0) ≤ B*(k : ℝ≥0)) (W : ℝ≥0) :
    efg n W ≤ k := by
  classical
  apply efg_le
  intro G w _
  let K : ℝ≥0 := k
  have positiveK : 0<K := by
    change (0 : ℝ≥0)<(k : ℝ≥0)
    exact_mod_cast positive
  let q := capped w
  let heavy := (graphEdges G).filter fun e => K⁻¹ ≤ q e
  let H := edgeDeletedGraph G heavy
  have heavyActual : heavy ⊆ graphEdges G := Finset.filter_subset _ _
  have residualArcs : graphEdges H = graphEdges G \ heavy := by
    ext e
    simp only [H,mem_graphEdges,edgeDeletedGraph,Finset.mem_sdiff]
  have residualBudget : totalEdgeWeight H q ≤ B := by
    refine (totalEdgeWeight_le_nonloop_count_mul H q K⁻¹ ?_).trans ?_
    · intro e member
      rw [residualArcs,Finset.mem_sdiff] at member
      by_cases loop : e.1 = e.2
      · simp [q,capped,loop]
      · rw [ite_eq_right loop]
        exact le_of_lt (lt_of_not_ge fun high => member.2 (Finset.mem_filter.mpr ⟨member.1,high⟩))
    · rw [← div_eq_mul_inv]
      exact (div_le_iff₀ positiveK).mpr enough
  have oracle : HasEdgeRoundingFactor H q (k : ℝ) :=
    WeakDecomposition.edge_factor_mono (efg_round_atMost hn H q residualBudget) (by exact_mod_cast known)
  refine ⟨by positivity,fun c => ?_⟩
  obtain ⟨Y,actual,cut,price⟩ := oracle.round c
  have yResidual : Y ⊆ graphEdges G \ heavy := by simpa only [residualArcs] using actual
  have valid : Y ∪ heavy ⊆ graphEdges G := Finset.union_subset (yResidual.trans Finset.sdiff_subset) heavyActual
  refine ⟨Y ∪ heavy,valid,?_,?_⟩
  · intro s t far p
    by_cases found : ∃ e ∈ p.edges, e ∈ heavy
    · obtain ⟨e,onPath,selected⟩ := found
      exact ⟨e,onPath,Finset.mem_union_right _ selected⟩
    · have avoids : p.EdgeAvoids heavy := fun e onPath selected => found ⟨e,onPath,selected⟩
      have cappedFar : (s,t) ∈ edgeThresholdDemands G q := capped_threshold G w far
      have residualFar : (s,t) ∈ edgeThresholdDemands H q := by
        apply (coe_le_edgeDistance_iff H q s t 1).mpr
        intro path
        exact (coe_le_edgeDistance_iff G q s t 1).mp cappedFar path.forgetEdgeDeletion
      obtain ⟨e,onPath,selected⟩ := cut s t residualFar (p.liftEdgeAvoiding heavy avoids)
      exact ⟨e,onPath,Finset.mem_union_left _ selected⟩
  · have disjoint : Disjoint Y heavy := Finset.disjoint_left.mpr fun _ hy hh =>
      (Finset.mem_sdiff.mp (yResidual hy)).2 hh
    have splitCut : edgeCutCost G c (Y ∪ heavy) = edgeCutCost H c Y + ∑ e ∈ heavy, c e := by
      rw [edgeCutCost_eq_sum_of_subset G c valid,Finset.sum_union disjoint,
        edgeCutCost_eq_sum_of_subset H c actual]
    have splitWeight : weightedEdgeCost H c q + (∑ e ∈ heavy, c e*q e) = weightedEdgeCost G c q := by
      unfold weightedEdgeCost
      rw [residualArcs]
      exact Finset.sum_sdiff heavyActual
    have payHeavy : (∑ e ∈ heavy, c e) ≤ K*(∑ e ∈ heavy, c e*q e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e selected
      have high : K⁻¹ ≤ q e := (Finset.mem_filter.mp selected).2
      have enough : 1 ≤ K*q e := (mul_inv_cancel₀ positiveK.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left high bot_le)
      calc
        _ = c e*1 := (mul_one _).symm
        _ ≤ c e*(K*q e) := mul_le_mul_of_nonneg_left enough bot_le
        _ = _ := by ring
    have payResidual : edgeCutCost H c Y ≤ K*weightedEdgeCost H c q := by exact_mod_cast price
    have increase : weightedEdgeCost G c q ≤ weightedEdgeCost G c w := by
      unfold weightedEdgeCost
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (capped_le w e) bot_le
    have cost : edgeCutCost G c (Y ∪ heavy) ≤ K*weightedEdgeCost G c w := by
      calc
        _ = _ := splitCut
        _ ≤ K*weightedEdgeCost H c q + K*(∑ e ∈ heavy, c e*q e) := add_le_add payResidual payHeavy
        _ = K*weightedEdgeCost G c q := by rw [← mul_add,splitWeight]
        _ ≤ _ := mul_le_mul_of_nonneg_left increase bot_le
    exact_mod_cast cost

theorem efg_eq_of_budget_mul_factor {n : ℕ} (hn : 0<n) {B W : ℝ≥0} (le : B≤W)
    (positive : 0<efg n B) (enough : ((n*(n-1) : ℕ) : ℝ≥0) ≤ B*(efg n B : ℝ≥0)) :
    efg n W = efg n B :=
  le_antisymm (efg_le_of_budget_mul_bound hn positive le_rfl enough W) (efg_mono_weight hn le)

end DirectedFlowCutGap.ExactFlowCutGap
