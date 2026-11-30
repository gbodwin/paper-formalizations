import DirectedFlowCutGap.ExactEdgeFactorSaturation
import DirectedFlowCutGap.SmallWeightEdgeFactor

/-! A simple path has at most `n-1` arcs. Its threshold cut gives a universal
bound on the exact factor, which closes the three-vertex formula. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal BigOperators

theorem efg_le_path_length (n : ℕ) (W : ℝ≥0) : efg n W ≤ n-1 := by
  by_cases small : n ≤ 1
  · rw [efg_zero_of_card_le_one small]
    exact Nat.zero_le _
  classical
  let k := n-1
  have positive : (0 : ℝ≥0) < (k : ℝ≥0) := Nat.cast_pos.mpr (by dsimp only [k]; omega)
  have reciprocal : (k : ℝ≥0)*(k : ℝ≥0)⁻¹ = 1 := mul_inv_cancel₀ positive.ne'
  apply efg_le
  intro G w _
  let X := (graphEdges G).filter fun e => (k : ℝ≥0)⁻¹ ≤ w e
  have actual : X ⊆ graphEdges G := Finset.filter_subset ..
  refine ⟨by positivity, fun c => ⟨X, actual, ?_, ?_⟩⟩
  · intro s t demand path
    have long := (coe_le_edgeDistance_iff G w s t 1).mp demand path
    have member : ∃ e ∈ path.edges, (k : ℝ≥0)⁻¹ ≤ w e := by
      by_contra! empty
      have hasEdge : path.edges.Nonempty := by
        by_contra absent
        rw [Finset.not_nonempty_iff_eq_empty] at absent
        simp [SimplePath.edgeWeight, absent] at long
      obtain ⟨e, inPath⟩ := hasEdge
      have strict : path.edgeWeight w < ∑ _e ∈ path.edges, (k : ℝ≥0)⁻¹ :=
        Finset.sum_lt_sum (fun a inPath => (empty a inPath).le) ⟨e, inPath, empty e inPath⟩
      have length := path.edgeLength_lt_card
      rw [Fintype.card_fin] at length
      have count : (path.edges.card : ℝ≥0) ≤ (k : ℝ≥0) := by
        rw [path.card_edges]
        exact_mod_cast (show path.edgeLength ≤ k from by dsimp only [k]; omega)
      have limit : (∑ _e ∈ path.edges, (k : ℝ≥0)⁻¹) ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← reciprocal]
        exact mul_le_mul_of_nonneg_right count (by positivity)
      exact (not_lt_of_ge long) (strict.trans_le limit)
    obtain ⟨e, inPath, enough⟩ := member
    exact ⟨e, inPath, Finset.mem_filter.mpr ⟨path.edges_subset_graphEdges inPath, enough⟩⟩
  · have paid (e : Fin n × Fin n) (member : e ∈ X) : c e ≤ (k : ℝ≥0)*(c e*w e) := by
      have enough := (Finset.mem_filter.mp member).2
      have one : (1 : ℝ≥0) ≤ (k : ℝ≥0)*w e :=
        reciprocal ▸ mul_le_mul_of_nonneg_left enough positive.le
      calc
        c e = 1*c e := (one_mul _).symm
        _ ≤ ((k : ℝ≥0)*w e)*c e := mul_le_mul_of_nonneg_right one (by positivity)
        _ = _ := by ring
    have cost : edgeCutCost G c X ≤ (k : ℝ≥0)*weightedEdgeCost G c w := by
      rw [edgeCutCost_eq_sum_of_subset G c actual, weightedEdgeCost, Finset.mul_sum]
      exact (Finset.sum_le_sum paid).trans
        (Finset.sum_le_sum_of_subset_of_nonneg actual (fun _ _ _ => bot_le))
    exact_mod_cast cost

theorem efg_three_eq_one {W : ℝ≥0} (lower : 1 ≤ W) (upper : W < 3/2) :
    efg 3 W = 1 :=
  le_antisymm (efg_three_le_one upper) (efg_pos_of_big_budget (by norm_num) lower)

theorem efg_three_eq_two {W : ℝ≥0} (lower : 3/2 ≤ W) : efg 3 W = 2 :=
  le_antisymm (efg_le_path_length 3 W) (two_le_efg_three_half.trans (efg_mono_weight (by norm_num) lower))

end DirectedFlowCutGap.ExactFlowCutGap
