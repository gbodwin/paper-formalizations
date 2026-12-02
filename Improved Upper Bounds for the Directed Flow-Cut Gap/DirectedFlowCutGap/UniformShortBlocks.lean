import DirectedFlowCutGap.UniformFamilyPad
import DirectedFlowCutGap.ExactEdgeWeightPadding

/-! Combine aligned block families and bound the frequency of each
original arc by the sum over its owning blocks. -/
namespace DirectedFlowCutGap.UniformShortBlocks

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

theorem joinAligned {n T overlap : Nat} (ht : 0 < T)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (K : ℝ) (nonnegative : 0 ≤ K)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (bounded : ∀ e ∈ graphEdges G, 0 < w e →
      ((Finset.univ : Finset ι).filter fun i => e ∈ graphEdges (restrictEdges G (blocks i))).card ≤ overlap)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (localFamily : ∀ i : ι,
      ∃ C : Fin T → Finset (Fin n × Fin n),
        (∀ t, C t ⊆ graphEdges (restrictEdges G (blocks i)) ∧
          IsIntegralEdgeCut (restrictEdges G (blocks i)) (C t)
            (edgeThresholdDemands (restrictEdges G (blocks i)) w)) ∧
        ∀ e, ((Finset.univ.filter fun t => e ∈ C t).card : ℝ)/(T : ℝ) ≤ K*(w e : ℝ)) :
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw ht X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ (overlap : ℝ)*K*(w e : ℝ) := by
  classical
  let H (i : ι) := restrictEdges G (blocks i)
  have compatible : ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ t, X t ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X t) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun t => e ∈ X t).card : ℝ)/(T : ℝ) ≤
        (overlap : ℝ)*K*(w e : ℝ) := by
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
      have bound : ((occurs.card : ℝ)/(T : ℝ)) ≤ (owners.card : ℝ)*(K*(w e : ℝ)) := by
        calc
          ((occurs.card : ℝ)/(T : ℝ)) ≤ ((∑ i ∈ owners, (hits i).card : ℕ) : ℝ)/(T : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr counts) denominator
          _ = ∑ i ∈ owners, ((hits i).card : ℝ)/(T : ℝ) := by
            rw [Nat.cast_sum, Finset.sum_div]
          _ ≤ ∑ _i ∈ owners, K*(w e : ℝ) := Finset.sum_le_sum fun i _ => marginal i e
          _ = _ := by simp
      calc
        ((occurs.card : ℝ)/(T : ℝ)) ≤ (owners.card : ℝ)*(K*(w e : ℝ)) := bound
        _ ≤ (overlap : ℝ)*K*(w e : ℝ) := by
          by_cases weight : 0 < w e
          · rw [show (overlap : ℝ)*K*w e = (overlap : ℝ)*(K*w e) by ring]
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
  obtain ⟨X, good, counts⟩ := compatible
  refine ⟨X, ?_, ?_⟩
  · exact fun _ supported => familyLaw_support ht X
      (fun Y => Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) good supported
  · intro e
    rw [familyLaw_marginal]
    exact counts e

private theorem countP_get {A : Type*} (xs : List A) (p : A → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin xs.length => p (xs.get i)).card =
      xs.countP (fun x => decide (p x)) := by
  classical
  let labels := List.finRange xs.length
  have enum : labels.map xs.get = xs := by
    change (List.ofFn fun i : Fin xs.length => i).map xs.get = xs
    rw [List.map_ofFn]
    exact List.ofFn_get xs
  have univ : labels.toFinset = Finset.univ := by ext i; simp [labels]
  calc
    _ = (labels.toFinset.filter fun i : Fin xs.length => p (xs.get i)).card := by rw [univ]
    _ = labels.countP (fun i : Fin xs.length => decide (p (xs.get i))) :=
      (List.nodup_finRange xs.length).card_eq_countP
    _ = (labels.map xs.get).countP (fun x => decide (p x)) := by
      simp only [List.countP_map, Function.comp_def]
    _ = _ := congrArg (List.countP (fun x => decide (p x))) enum

private theorem countP_get_cast {A : Type*} (xs : List A) {size : Nat} (same : xs.length = size)
    (p : A → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin size => p (xs.get (Fin.cast same.symm i))).card =
      xs.countP (fun x => decide (p x)) := by
  subst size
  exact countP_get xs p

theorem joinShort {n T overlap : Nat} (ht : 0 < T)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (K : ℝ) (nonnegative : 0 ≤ K)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (bounded : ∀ e ∈ graphEdges G, 0 < w e →
      ((Finset.univ : Finset ι).filter fun i => e ∈ graphEdges (restrictEdges G (blocks i))).card ≤ overlap)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (localFamily : ∀ i : ι,
      let H := restrictEdges G (blocks i)
      ∃ L : List (Finset (Fin n × Fin n)), 0 < L.length ∧ L.length ≤ T ∧
        (∀ X ∈ L, X ⊆ graphEdges H ∧ IsIntegralEdgeCut H X (edgeThresholdDemands H w)) ∧
        ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ K*(w e : ℝ)) :
    ∃ X : Fin T → Finset (Fin n × Fin n),
      let law := familyLaw ht X
      (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ (overlap : ℝ)*(2*K)*(w e : ℝ) := by
  classical
  apply joinAligned ht G w (2*K) (by positivity) blocks bounded covers
  intro i
  obtain ⟨L, present, fits, good, marginal⟩ := localFamily i
  let padded := UniformFamilyPad.repeatTo L T
  have length : padded.length = T := UniformFamilyPad.repeatTo_length L T present
  let choose (t : Fin T) := padded.get (Fin.cast length.symm t)
  refine ⟨choose, fun t => good _ (UniformFamilyPad.repeatTo_member (List.get_mem padded _)), ?_⟩
  intro e
  have count : (Finset.univ.filter fun t : Fin T => e ∈ choose t).card =
      padded.countP fun cut => decide (e ∈ cut) := by
    exact countP_get_cast padded length (fun cut => e ∈ cut)
  rw [count]
  calc
    _ ≤ 2 * ((L.countP (fun cut => decide (e ∈ cut)) : ℝ) / (L.length : ℝ)) :=
      UniformFamilyPad.repeatTo_frequency L T _ present fits
    _ ≤ 2 * (K * (w e : ℝ)) := mul_le_mul_of_nonneg_left (marginal e) (by norm_num)
    _ = _ := by ring

end -- noncomputable section
end DirectedFlowCutGap.UniformShortBlocks
