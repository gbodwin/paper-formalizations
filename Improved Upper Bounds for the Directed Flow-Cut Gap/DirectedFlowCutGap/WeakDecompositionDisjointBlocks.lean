import DirectedFlowCutGap.ExactEdgeWeightPadding
import DirectedFlowCutGap.WeakDecompositionPositiveArcCount

/-! Synchronize the uniform choices on sets of arcs with disjoint positive
supports. The common horizon uses the original total and exact factor.
Zero-weight arcs may occur in several restrictions. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

private theorem restriction_original_edges {n : ℕ} (G : Digraph (Fin n)) (S : Finset (Fin n × Fin n)) :
    graphEdges (restrictEdges G S) ⊆ graphEdges G := by
  intro e present
  exact (mem_graphEdges G e).mpr ((mem_graphEdges (restrictEdges G S) e).mp present).1

private theorem restriction_thresholds {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (S : Finset (Fin n × Fin n)) :
    edgeThresholdDemands G w ⊆ edgeThresholdDemands (restrictEdges G S) w := by
  rintro ⟨s,t⟩ far
  apply (coe_le_edgeDistance_iff (restrictEdges G S) w s t 1).mpr
  intro p
  exact (coe_le_edgeDistance_iff G w s t 1).mp far p.forgetRestriction

/-- Each threshold path lies in some block. Different paths for a demand may
use different blocks. The small-mass budget is checked separately per block. -/
theorem edge_uniform_of_blocks_disjoint_on_positive_arcs {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (separate : ∀ {e}, 0 < w e → ∀ {i j}, e ∈ blocks i → e ∈ blocks j → i = j)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (small : let α : ℝ := efg n (totalEdgeWeight G w)
      ∀ i, α*smallEdgeMass (restrictEdges G (blocks i)) w (4*α*(k : ℝ))⁻¹ ≤ 1/4) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let T := smallMassHorizon n k (totalEdgeWeight G w) α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw (show 0 < T from Nat.zero_lt_succ _) X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let α : ℝ := efg n W
  let T := smallMassHorizon n k W α
  have ht : 0 < T := Nat.zero_lt_succ _
  let H (i : ι) := restrictEdges G (blocks i)
  have compatible : ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ t, X t ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X t) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun t => e ∈ X t).card : ℝ)/(T : ℝ) ≤ 8*α*(w e : ℝ) := by
    by_cases positive : 0 < α
    · have localFamily (i : ι) :
          ∃ C : Fin T → Finset (Fin n × Fin n),
            (∀ t, C t ⊆ graphEdges (H i) ∧ IsIntegralEdgeCut (H i) (C t) (edgeThresholdDemands (H i) w)) ∧
            ∀ e, ((Finset.univ.filter fun t => e ∈ C t).card : ℝ)/(T : ℝ) ≤ 8*α*(w e : ℝ) := by
        have cap : totalEdgeWeight (H i) w ≤ W :=
          Finset.sum_le_sum_of_subset (f := w) (restriction_original_edges G (blocks i))
        exact edge_family_of_small_mass_atMost (H i) w α k W cap (Fintype.card_fin n) hn hk positive
          (efg_round_atMost hn (H i) w cap) (small i)
      choose cut valid marginal using localFamily
      let joined (t : Fin T) := Finset.univ.biUnion fun i => cut i t
      have contained (i : ι) (t : Fin T) {e : Fin n × Fin n} (inside : e ∈ cut i t) : e ∈ blocks i :=
        ((mem_graphEdges (H i) e).mp ((valid i t).1 inside)).2
      refine ⟨joined, ?_, ?_⟩
      · intro t
        constructor
        · intro e inJoined
          obtain ⟨i, _, inside⟩ := Finset.mem_biUnion.mp inJoined
          exact restriction_original_edges G (blocks i) ((valid i t).1 inside)
        · intro s u far path
          obtain ⟨i, inside⟩ := covers s u far path
          let localPath := path.restrictTo (blocks i) inside
          obtain ⟨e, onPath, inCut⟩ := (valid i t).2 s u (restriction_thresholds G w (blocks i) far) localPath
          have originalPath : e ∈ path.edges := onPath
          exact ⟨e, originalPath, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, inCut⟩⟩
      · intro e
        have empty_marginal (none : ∀ t, e ∉ joined t) :
            ((Finset.univ.filter fun t => e ∈ joined t).card : ℝ)/(T : ℝ) ≤ 8*α*(w e : ℝ) := by
          have empty : (Finset.univ.filter fun t : Fin T => e ∈ joined t) = ∅ := by
            ext t
            simp [none t]
          rw [empty, Finset.card_empty, Nat.cast_zero, zero_div]
          positivity
        by_cases zero : w e = 0
        · apply empty_marginal
          intro t found
          obtain ⟨i, _, inside⟩ := Finset.mem_biUnion.mp found
          let chosen := Finset.univ.filter fun t : Fin T => e ∈ cut i t
          have cap : (chosen.card : ℝ)/(T : ℝ) ≤ 0 := by
            simpa only [zero, NNReal.coe_zero, mul_zero, chosen] using marginal i e
          have denominator : 0 < (T : ℝ) := by exact_mod_cast ht
          have noCount : (chosen.card : ℝ) ≤ 0 := by
            simpa only [zero_mul] using (div_le_iff₀ denominator).mp cap
          have none : chosen = ∅ :=
            Finset.card_eq_zero.mp (Nat.le_zero.mp (by exact_mod_cast noCount))
          have present : t ∈ chosen := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩
          rw [none] at present
          simp at present
        · have weight : 0 < w e := pos_iff_ne_zero.mpr zero
          by_cases covered : ∃ i, e ∈ blocks i
          · obtain ⟨i, owner⟩ := covered
            have member (t : Fin T) : e ∈ joined t ↔ e ∈ cut i t := by
              constructor
              · intro found
                obtain ⟨j, _, inside⟩ := Finset.mem_biUnion.mp found
                simpa only [separate weight (contained j t inside) owner] using inside
              · intro inside
                exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, inside⟩
            have same : (Finset.univ.filter fun t : Fin T => e ∈ joined t) =
                (Finset.univ.filter fun t : Fin T => e ∈ cut i t) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, member]
            rw [same]
            exact marginal i e
          · exact empty_marginal fun t found => by
              obtain ⟨i, _, inside⟩ := Finset.mem_biUnion.mp found
              exact covered ⟨i, contained i t inside⟩
    · have oracle : HasEdgeRoundingFactor G w α := efg_bound n W G w rfl
      have zero : α=0 := le_antisymm (le_of_not_gt positive) oracle.nonneg
      obtain ⟨Y,ok,cost⟩ := oracle.real_cost_round (fun _ => 1) (fun _ => zero_le_one)
      have zero_card : (Y.card : ℝ) ≤ 0 := by simpa [zero] using cost
      have empty : Y=∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (by exact_mod_cast zero_card))
      subst Y
      exact ⟨fun _ => ∅, fun _ => ok, by simp [zero]⟩
  obtain ⟨X, good, counts⟩ := compatible
  refine ⟨X, ?_, ?_⟩
  · exact fun _ supported => familyLaw_support ht X
      (fun Y => Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) good supported
  · intro e
    rw [familyLaw_marginal]
    exact counts e

theorem edge_uniform_of_disjoint_path_blocks {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (separate : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (small : let α : ℝ := efg n (totalEdgeWeight G w)
      ∀ i, α*smallEdgeMass (restrictEdges G (blocks i)) w (4*α*(k : ℝ))⁻¹ ≤ 1/4) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let T := smallMassHorizon n k (totalEdgeWeight G w) α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw (show 0 < T from Nat.zero_lt_succ _) X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(w e : ℝ) := by
  apply edge_uniform_of_blocks_disjoint_on_positive_arcs hn hk G w blocks _ covers small
  intro e _ i j left right
  by_contra different
  exact (Finset.disjoint_left.mp (separate different)) left right

theorem edge_uniform_of_positive_disjoint_blocks_arc_count {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (separate : ∀ {e}, 0 < w e → ∀ {i j}, e ∈ blocks i → e ∈ blocks j → i = j)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (few : ∀ i, (positiveArcs (restrictEdges G (blocks i)) w).card ≤ k) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let T := smallMassHorizon n k (totalEdgeWeight G w) α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw (show 0 < T from Nat.zero_lt_succ _) X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(w e : ℝ) := by
  apply edge_uniform_of_blocks_disjoint_on_positive_arcs hn hk G w blocks separate covers
  let α : ℝ := efg n (totalEdgeWeight G w)
  change ∀ i : ι, α*smallEdgeMass (restrictEdges G (blocks i)) w (4*α*(k : ℝ))⁻¹ ≤ 1/4
  intro i
  by_cases zero : α = 0
  · rw [zero, zero_mul]
    norm_num
  · have positive : 0 < α := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm zero)
    let δ := (4*α*(k : ℝ))⁻¹
    have nonneg : 0 ≤ δ := by unfold δ; positivity
    have count : ((positiveArcs (restrictEdges G (blocks i)) w).card : ℝ) ≤ k := Nat.cast_le.mpr (few i)
    have bound := (smallEdgeMass_le_positive_arc_count (restrictEdges G (blocks i)) w δ nonneg).trans
      (mul_le_mul_of_nonneg_right count nonneg)
    exact (mul_le_mul_of_nonneg_left bound positive.le).trans_eq (by unfold δ; field_simp)

theorem edge_uniform_of_disjoint_blocks_positive_arc_count {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (separate : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (few : ∀ i, (positiveArcs (restrictEdges G (blocks i)) w).card ≤ k) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let T := smallMassHorizon n k (totalEdgeWeight G w) α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw (show 0 < T from Nat.zero_lt_succ _) X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(w e : ℝ) := by
  apply edge_uniform_of_positive_disjoint_blocks_arc_count hn hk G w blocks _ covers few
  intro e _ i j left right
  by_contra different
  exact (Finset.disjoint_left.mp (separate different)) left right

private def labelEdges {n : ℕ} {ι : Type*} [DecidableEq ι] (G : Digraph (Fin n))
    (label : Fin n → ι) (i : ι) : Finset (Fin n × Fin n) :=
  (graphEdges G).filter fun e => label e.1 = i

/-- It suffices to bound positive arcs per weak component, even if the
total number of positive arcs across the components exceeds that bound. -/
theorem edge_uniform_of_weak_components_positive_arc_count {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (label : Fin n → ι)
    (same : ∀ ⦃s t⦄, G.Adj s t → label s = label t)
    (few : ∀ i, ((positiveArcs G w).filter fun e => label e.1 = i).card ≤ k) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let T := smallMassHorizon n k (totalEdgeWeight G w) α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw (show 0 < T from Nat.zero_lt_succ _) X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(w e : ℝ) := by
  classical
  apply edge_uniform_of_disjoint_blocks_positive_arc_count hn hk G w (labelEdges G label)
  · intro i j different
    apply Finset.disjoint_left.mpr
    intro e left right
    exact different ((Finset.mem_filter.mp left).2.symm.trans (Finset.mem_filter.mp right).2)
  · intro s t _ path
    refine ⟨label s, ?_⟩
    have stays (i : Fin (path.edgeLength+1)) : label (path.vertex i) = label s := by
      induction i using Fin.induction with
      | zero => rw [path.source_eq]
      | succ i earlier => exact (same (path.adjacent i)).symm.trans earlier
    intro e inPath
    obtain ⟨i,rfl⟩ := (path.mem_edges e).mp inPath
    exact Finset.mem_filter.mpr ⟨(mem_graphEdges G _).mpr (path.adjacent i), stays i.castSucc⟩
  · intro i
    have edges : positiveArcs (restrictEdges G (labelEdges G label i)) w =
        (positiveArcs G w).filter fun e => label e.1 = i := by
      ext e
      simp only [positiveArcs, Finset.mem_filter, mem_graphEdges, restrictEdges, labelEdges]
      tauto
    rw [edges]
    exact few i

end
end DirectedFlowCutGap.ExactFlowCutGap
