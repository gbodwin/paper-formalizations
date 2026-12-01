import DirectedFlowCutGap.ExactFourCycleEdgeFactor

/-! A small positive surplus gives a closed exact edge factor. Every
reachable threshold path uses all arcs heavier than the surplus. A cheapest
such arc gives the price bound as soon as their combined weight is large
enough. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal ENNReal

private noncomputable def forcedArcs {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (W : ℝ≥0) :=
  (graphEdges G).filter fun e => W < 1+w e

private theorem forcedArcs_on_path {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {W : ℝ≥0} (total : totalEdgeWeight G w=W) {s t : Fin n}
    (p : SimplePath G s t) (far : (s,t) ∈ edgeThresholdDemands G w) :
    forcedArcs G w W ⊆ p.edges := by
  intro e seen
  obtain ⟨actual,forced⟩ := Finset.mem_filter.mp seen
  have lower := (coe_le_edgeDistance_iff G w s t 1).mp far p
  by_contra missing
  have subset : insert e p.edges ⊆ graphEdges G :=
    Finset.insert_subset_iff.mpr ⟨actual,p.edges_subset_graphEdges⟩
  have sum : w e+p.edgeWeight w ≤ W := by
    rw [← total]
    simpa only [SimplePath.edgeWeight,totalEdgeWeight,Finset.sum_insert missing] using
      Finset.sum_le_sum_of_subset (f:=w) subset
  have above : W < w e+1 := by
    rw [add_comm (w e) 1]
    exact forced
  exact (not_lt_of_ge sum) (above.trans_le (add_le_add le_rfl lower))

private theorem forcedArcs_mass {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {W reserve : ℝ≥0} (total : totalEdgeWeight G w=W) (lower : 1≤W)
    (fits : ((n-1 : ℕ) : ℝ≥0)*(W-1)+reserve ≤ 1) {s t : Fin n}
    (p : SimplePath G s t) (far : (s,t) ∈ edgeThresholdDemands G w) :
    reserve ≤ ∑ e ∈ forcedArcs G w W, w e := by
  let fixed := forcedArcs G w W
  have inside : fixed ⊆ p.edges := forcedArcs_on_path G w total p far
  have count : p.edges.card ≤ n-1 := by
    rw [SimplePath.card_edges]
    have length := p.edgeLength_lt_card
    simp only [Fintype.card_fin] at length
    omega
  have off : (∑ e ∈ p.edges \ fixed, w e) ≤ ((n-1 : ℕ) : ℝ≥0)*(W-1) := by
    calc
      _ ≤ ∑ _ ∈ p.edges \ fixed, (W-1) := by
        apply Finset.sum_le_sum
        intro e member
        have reached := Finset.mem_sdiff.mp member
        have paid : 1+w e ≤ W := le_of_not_gt fun big => reached.2
          (Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges reached.1,big⟩)
        exact (le_tsub_iff_right lower).mpr (by simpa only [add_comm] using paid)
      _ = ((p.edges \ fixed).card : ℝ≥0)*(W-1) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans count)) zero_le
  have enough := (coe_le_edgeDistance_iff G w s t 1).mp far p
  rw [SimplePath.edgeWeight,← Finset.sum_sdiff inside (f:=w)] at enough
  exact (add_le_add_iff_left _).mp (fits.trans (enough.trans (add_le_add off le_rfl)))

/-- A bound on the weight of nonmandatory arcs along a simple path gives a
uniform upper bound on the exact edge gap, even with arbitrary real prices. -/
theorem efg_le_of_small_surplus {n k : ℕ} (positive : 0<k) {W : ℝ≥0}
    (lower : 1≤W) (fits : ((n-1 : ℕ) : ℝ≥0)*(W-1)+1/(k : ℝ≥0) ≤ 1) : efg n W ≤ k := by
  classical
  apply efg_le
  intro G w total
  refine ⟨by positivity,fun c => ?_⟩
  by_cases existsPath : ∃ s t, (s,t) ∈ edgeThresholdDemands G w ∧ Nonempty (SimplePath G s t)
  · obtain ⟨s,t,far,⟨path⟩⟩ := existsPath
    let fixed := forcedArcs G w W
    have kPositive : 0<(k : ℝ≥0) := Nat.cast_pos.mpr positive
    have mass : 1/(k : ℝ≥0) ≤ ∑ e ∈ fixed, w e := forcedArcs_mass G w total lower fits path far
    have nonempty : fixed.Nonempty := by
      by_contra! empty
      rw [empty,Finset.sum_empty] at mass
      exact (not_le_of_gt (one_div_pos.mpr kPositive)) mass
    obtain ⟨e,member,cheapest⟩ := Finset.exists_min_image fixed c nonempty
    have actual : {e} ⊆ graphEdges G := Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp member).1
    refine ⟨{e},actual,fun u v far' path' => ?_,?_⟩
    · exact ⟨e,forcedArcs_on_path G w total path' far' member,Finset.mem_singleton_self _⟩
    · have weighted : c e*(1/(k : ℝ≥0)) ≤ weightedEdgeCost G c w := by
        calc
          _ ≤ c e*(∑ f ∈ fixed, w f) := mul_le_mul_of_nonneg_left mass zero_le
          _ = ∑ f ∈ fixed, c e*w f := Finset.mul_sum ..
          _ ≤ ∑ f ∈ fixed, c f*w f := Finset.sum_le_sum fun f mem =>
            mul_le_mul_of_nonneg_right (cheapest f mem) zero_le
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      rw [← mul_div_assoc, mul_one] at weighted
      have paid := (div_le_iff₀ kPositive).mp weighted
      rw [edgeCutCost_eq_sum_of_subset G c actual,Finset.sum_singleton]
      have same : c e ≤ (k : ℝ≥0)*weightedEdgeCost G c w := by simpa only [mul_comm] using paid
      exact_mod_cast same
  · refine ⟨∅,Finset.empty_subset _,fun s t far path => (existsPath ⟨s,t,far,⟨path⟩⟩).elim,?_⟩
    simp only [edgeCutCost,Finset.filter_empty,Finset.sum_empty,NNReal.coe_zero]
    positivity

/-- Just above total weight one, the cheapest mandatory arc matches the
four-cycle lower bound. The right endpoint of this interval is included. -/
theorem efg_eq_two_of_small_surplus {n : ℕ} (nodes : 4≤n) {W : ℝ≥0} (above : 1<W)
    (fits : ((n-1 : ℕ) : ℝ≥0)*(W-1) ≤ 1/2) : efg n W=2 := by
  apply le_antisymm _ (two_le_efg_of_four_le_of_one_lt nodes above)
  apply efg_le_of_small_surplus (by decide) above.le
  have total : (1/2 : ℝ≥0)+1/2=1 := by norm_num
  exact (add_le_add fits le_rfl).trans_eq total

end DirectedFlowCutGap.ExactFlowCutGap
