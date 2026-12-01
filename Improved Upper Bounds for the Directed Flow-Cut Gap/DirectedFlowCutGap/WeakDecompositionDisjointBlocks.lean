import DirectedFlowCutGap.ExactEdgeWeightPadding
import DirectedFlowCutGap.WeakDecompositionPositiveArcCount

/-! Synchronize the uniform choices on sets of arcs with bounded positive
overlap. The common horizon uses the original total and exact factor.
Zero-weight arcs may occur in any number of restrictions. -/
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

/-- An actual positive-weight arc may belong to several path blocks. Its
number of owners bounds the loss from joining their cuts. -/
theorem edge_uniform_of_bounded_block_overlap {n k overlap : ℕ} (hn : 0 < n) (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (bounded : ∀ e ∈ graphEdges G, 0 < w e →
      ((Finset.univ : Finset ι).filter fun i => e ∈ graphEdges (restrictEdges G (blocks i))).card ≤ overlap)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (small : let α : ℝ := efg n (totalEdgeWeight G w)
      ∀ i, α*smallEdgeMass (restrictEdges G (blocks i)) w (4*α*(k : ℝ))⁻¹ ≤ 1/4) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let T := smallMassHorizon n k (totalEdgeWeight G w) α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw (show 0 < T from Nat.zero_lt_succ _) X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*(overlap : ℝ)*α*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let α : ℝ := efg n W
  let T := smallMassHorizon n k W α
  have ht : 0 < T := Nat.zero_lt_succ _
  let H (i : ι) := restrictEdges G (blocks i)
  have compatible : ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ t, X t ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X t) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun t => e ∈ X t).card : ℝ)/(T : ℝ) ≤ 8*(overlap : ℝ)*α*(w e : ℝ) := by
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
        let owners := Finset.univ.filter fun i => e ∈ graphEdges (H i)
        let hits (i : ι) := Finset.univ.filter fun t : Fin T => e ∈ cut i t
        let occurs := Finset.univ.filter fun t : Fin T => e ∈ joined t
        have subset : occurs ⊆ owners.biUnion hits := by
          intro t seen
          obtain ⟨i, _, inside⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp seen).2
          refine Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (valid i t).1 inside⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inside⟩
        have counts : occurs.card ≤ ∑ i ∈ owners, (hits i).card :=
          (Finset.card_le_card subset).trans Finset.card_biUnion_le
        have denominator : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
        have bound : ((occurs.card : ℝ)/(T : ℝ)) ≤ (owners.card : ℝ)*(8*α*(w e : ℝ)) := by
          calc
            ((occurs.card : ℝ)/(T : ℝ)) ≤ ((∑ i ∈ owners, (hits i).card : ℕ) : ℝ)/(T : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr counts) denominator
            _ = ∑ i ∈ owners, ((hits i).card : ℝ)/(T : ℝ) := by
              rw [Nat.cast_sum, Finset.sum_div]
            _ ≤ ∑ _i ∈ owners, 8*α*(w e : ℝ) := Finset.sum_le_sum fun i _ => marginal i e
            _ = _ := by simp
        calc
          ((occurs.card : ℝ)/(T : ℝ)) ≤ (owners.card : ℝ)*(8*α*(w e : ℝ)) := bound
          _ ≤ 8*(overlap : ℝ)*α*(w e : ℝ) := by
            by_cases weight : 0 < w e
            · rw [show (8 : ℝ)*overlap*α*w e = (overlap : ℝ)*(8*α*w e) by ring]
              have cardBound : owners.card ≤ overlap := by
                by_cases realEdge : e ∈ graphEdges G
                · exact bounded e realEdge weight
                · have empty : owners = ∅ := by
                    apply Finset.eq_empty_iff_forall_notMem.mpr
                    intro i member
                    exact realEdge (restriction_original_edges G (blocks i) (Finset.mem_filter.mp member).2)
                  rw [empty, Finset.card_empty]
                  exact Nat.zero_le _
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cardBound) (by positivity)
            · have zero : w e = 0 := le_antisymm (le_of_not_gt weight) zero_le
              simp [zero]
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
  have atMostOne (e : Fin n × Fin n) (_ : e ∈ graphEdges G) (weight : 0 < w e) :
      ((Finset.univ : Finset ι).filter fun i => e ∈ graphEdges (restrictEdges G (blocks i))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    apply separate weight
    · exact ((mem_graphEdges (restrictEdges G (blocks i)) e).mp (Finset.mem_filter.mp hi).2).2
    · exact ((mem_graphEdges (restrictEdges G (blocks j)) e).mp (Finset.mem_filter.mp hj).2).2
  simpa only [Nat.cast_one, mul_one] using
    edge_uniform_of_bounded_block_overlap (overlap := 1) hn hk G w blocks atMostOne covers small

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

private theorem smallMass_of_arc_count {n k : ℕ} (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type*} (blocks : ι → Finset (Fin n × Fin n))
    (few : ∀ i, (positiveArcs (restrictEdges G (blocks i)) w).card ≤ k) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    ∀ i, α*smallEdgeMass (restrictEdges G (blocks i)) w (4*α*(k : ℝ))⁻¹ ≤ 1/4 := by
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

/-- Bounding the number of positive arcs per block gives the same common list length. -/
theorem edge_uniform_of_bounded_block_overlap_arc_count {n k overlap : ℕ} (hn : 0 < n) (hk : 0 < k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (bounded : ∀ e ∈ graphEdges G, 0 < w e →
      ((Finset.univ : Finset ι).filter fun i => e ∈ graphEdges (restrictEdges G (blocks i))).card ≤ overlap)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (few : ∀ i, (positiveArcs (restrictEdges G (blocks i)) w).card ≤ k) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    let T := smallMassHorizon n k (totalEdgeWeight G w) α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw (show 0 < T from Nat.zero_lt_succ _) X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*(overlap : ℝ)*α*(w e : ℝ) := by
  exact edge_uniform_of_bounded_block_overlap hn hk G w blocks bounded covers
    (smallMass_of_arc_count hk G w blocks few)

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
  exact smallMass_of_arc_count hk G w blocks few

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
