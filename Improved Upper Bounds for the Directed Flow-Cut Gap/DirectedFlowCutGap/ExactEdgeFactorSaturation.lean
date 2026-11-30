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

end DirectedFlowCutGap.ExactFlowCutGap
