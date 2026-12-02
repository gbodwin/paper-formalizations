import DirectedFlowCutGap.UniformFamilyPad
import DirectedFlowCutGap.ExactEdgeWeightPadding

/-! Combine aligned block families and bound the frequency of each
original arc by the sum over its owning blocks. -/
namespace DirectedFlowCutGap.UniformShortBlocks

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

def alignedFamily {T : Nat} {ι A : Type*} [Fintype ι] [DecidableEq A]
    (cut : ι → Fin T → Finset A) (t : Fin T) : Finset A :=
  Finset.univ.biUnion fun i => cut i t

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

theorem alignedFamily_spec {n T overlap : Nat} (ht : 0 < T)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (K : ℝ) (nonnegative : 0 ≤ K)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (bounded : ∀ e ∈ graphEdges G, 0 < w e →
      ((Finset.univ : Finset ι).filter fun i => e ∈ graphEdges (restrictEdges G (blocks i))).card ≤ overlap)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (cut : ι → Fin T → Finset (Fin n × Fin n))
    (valid : ∀ i t, cut i t ⊆ graphEdges (restrictEdges G (blocks i)) ∧
      IsIntegralEdgeCut (restrictEdges G (blocks i)) (cut i t)
        (edgeThresholdDemands (restrictEdges G (blocks i)) w))
    (marginal : ∀ i e,
      ((Finset.univ.filter fun t => e ∈ cut i t).card : ℝ)/(T : ℝ) ≤ K*(w e : ℝ)) :
    let law := familyLaw ht (alignedFamily cut)
    (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
    ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ (overlap : ℝ)*K*(w e : ℝ) := by
  classical
  let H (i : ι) := restrictEdges G (blocks i)
  let joined := alignedFamily cut
  have checked :
      (∀ t, joined t ⊆ graphEdges G ∧ IsIntegralEdgeCut G (joined t) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun t => e ∈ joined t).card : ℝ)/(T : ℝ) ≤
        (overlap : ℝ)*K*(w e : ℝ) := by
    refine ⟨?_, ?_⟩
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
  refine ⟨?_, ?_⟩
  · exact fun Y supported => familyLaw_support ht joined
      (fun X => X ⊆ graphEdges G ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G w)) checked.1 supported
  · intro e
    rw [familyLaw_marginal]
    exact checked.2 e

def atPadded {T : Nat} {A : Type*} [DecidableEq A]
    (family : List (Finset A)) (t : Fin T) : Finset A :=
  family[t.val % family.length]?.getD ∅

theorem atPadded_eq {T : Nat} {A : Type*} [DecidableEq A]
    (family : List (Finset A)) (t : Fin T) :
    atPadded family t = (UniformFamilyPad.repeatTo family T)[t.val]?.getD ∅ := by
  cases family with
  | nil => simp [atPadded, UniformFamilyPad.repeatTo]
  | cons item tail =>
    unfold atPadded
    rw [UniformFamilyPad.repeatTo_lookup _ t (by simp)]

theorem atPadded_get {T : Nat} {A : Type*} [DecidableEq A]
    (family : List (Finset A)) (t : Fin T) (present : 0 < family.length) :
    atPadded family t =
      (UniformFamilyPad.repeatTo family T).get
        (Fin.cast (UniformFamilyPad.repeatTo_length family T present).symm t) := by
  have within : t.val < (UniformFamilyPad.repeatTo family T).length := by
    rw [UniformFamilyPad.repeatTo_length family T present]
    exact t.isLt
  rw [atPadded_eq, List.getElem?_eq_getElem within]
  rfl

def shortFamily {T : Nat} {ι A : Type*} [Fintype ι] [DecidableEq A]
    (families : ι → List (Finset A)) (t : Fin T) : Finset A :=
  alignedFamily (fun i j => atPadded (families i) j) t

theorem shortFamily_spec {n T overlap : Nat} (ht : 0 < T)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (K : ℝ) (nonnegative : 0 ≤ K)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (bounded : ∀ e ∈ graphEdges G, 0 < w e →
      ((Finset.univ : Finset ι).filter fun i => e ∈ graphEdges (restrictEdges G (blocks i))).card ≤ overlap)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ p : SimplePath G s t, ∃ i, p.edges ⊆ blocks i)
    (families : ι → List (Finset (Fin n × Fin n)))
    (localFamily : ∀ i : ι,
      let H := restrictEdges G (blocks i)
      let L := families i
      0 < L.length ∧ L.length ≤ T ∧
        (∀ X ∈ L, X ⊆ graphEdges H ∧ IsIntegralEdgeCut H X (edgeThresholdDemands H w)) ∧
        ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ K*(w e : ℝ)) :
    let law := familyLaw ht (shortFamily families)
    (∀ Y ∈ law.support, Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w)) ∧
    ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ (overlap : ℝ)*(2*K)*(w e : ℝ) := by
  classical
  apply alignedFamily_spec ht G w (2*K) (by positivity) blocks bounded covers
  · intro i t
    obtain ⟨present, _, valid, _⟩ := localFamily i
    rw [atPadded_get (families i) t present]
    exact valid _ (UniformFamilyPad.repeatTo_member (List.get_mem _ _))
  · intro i e
    obtain ⟨present, fits, _, marginal⟩ := localFamily i
    let L := families i
    let padded := UniformFamilyPad.repeatTo L T
    have length : padded.length = T := UniformFamilyPad.repeatTo_length L T present
    have count : (Finset.univ.filter fun t : Fin T => e ∈ atPadded L t).card =
        padded.countP fun cut => decide (e ∈ cut) := by
      simp_rw [atPadded_get L _ present]
      exact countP_get_cast padded length (fun cut => e ∈ cut)
    change ((Finset.univ.filter fun t : Fin T => e ∈ atPadded L t).card : ℝ)/(T : ℝ) ≤ _
    rw [count]
    calc
      _ ≤ 2 * ((L.countP (fun cut => decide (e ∈ cut)) : ℝ) / (L.length : ℝ)) :=
        UniformFamilyPad.repeatTo_frequency L T _ present fits
      _ ≤ 2 * (K * (w e : ℝ)) := mul_le_mul_of_nonneg_left (marginal e) (by norm_num)
      _ = _ := by ring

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
  choose cuts valid marginal using localFamily
  exact ⟨alignedFamily cuts, alignedFamily_spec ht G w K nonnegative blocks bounded covers cuts valid marginal⟩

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
  choose families present fits valid marginal using localFamily
  exact ⟨shortFamily families, shortFamily_spec ht G w K nonnegative blocks bounded covers families
    (fun i => ⟨present i, fits i, valid i, marginal i⟩)⟩

end DirectedFlowCutGap.UniformShortBlocks
