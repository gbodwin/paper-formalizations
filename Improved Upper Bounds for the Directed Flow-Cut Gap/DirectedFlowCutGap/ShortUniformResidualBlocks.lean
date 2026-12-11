import DirectedFlowCutGap.ShortUniformResidualMarginal
import DirectedFlowCutGap.UniformShortBlocks

/-! Align the cuts from disjoint residual path blocks at a fixed length.
The paid cut is shared and no additional marginal factor is incurred. -/
namespace DirectedFlowCutGap.ShortUniformResidualBlocks

open scoped NNReal ENNReal
open ShortUniformMarginal (compact_law_exact_length positiveNonloopArcs)
open ShortUniformResidualMarginal (paidArcs residualArcs mem_residualArcs residualArcs_subset)
open ShortUniformConstrainedMarginal (constrainedArcs)
open ExactFlowCutGap (efg edge_law)
open UniformShortBlocks (alignedFamily)

noncomputable section

private theorem frequency_get {A : Type} (L : List A) {T : Nat} (size : L.length = T)
    (P : A → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin T => P (L.get (Fin.cast size.symm i))).card =
      L.countP (fun a => decide (P a)) := by
  subst T
  let labels := List.finRange L.length
  have all : labels.toFinset = Finset.univ := by ext i; simp [labels]
  have enumerated : labels.map L.get = L := by
    change (List.ofFn fun i : Fin L.length => i).map L.get = L
    rw [List.map_ofFn]
    exact List.ofFn_get L
  change (Finset.univ.filter fun i : Fin L.length => P (L.get i)).card = _
  calc
    _ = (labels.toFinset.filter fun i : Fin L.length => P (L.get i)).card := by rw [all]
    _ = labels.countP (fun i : Fin L.length => decide (P (L.get i))) :=
      (List.nodup_finRange L.length).card_eq_countP
    _ = (labels.map L.get).countP (fun a => decide (P a)) := by
      simp only [List.countP_map,Function.comp_def]
    _ = _ := congrArg (List.countP (fun a => decide (P a))) enumerated

theorem countP_ofFn_eq_card {A : Type} {T : Nat} (F : Fin T → A)
    (P : A → Prop) [DecidablePred P] :
    (List.ofFn F).countP (fun a => decide (P a)) =
      (Finset.univ.filter fun i => P (F i)).card := by
  simpa only [List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using
    (frequency_get (List.ofFn F) List.length_ofFn P).symm

/-- Every surviving demand path needs its residual coordinates within one
block. A common horizon uses the largest block, with the original factor. -/
theorem edge_uniform_at_original_residual_block_count {n k : Nat}
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type} [Fintype ι] (blocks : ι → Finset (Fin n × Fin n))
    (separate : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w → ∀ path : SimplePath G s t,
      Disjoint path.edges (paidArcs G w) → ∃ i, path.edges ∩ residualArcs G w ⊆ blocks i)
    (few : ∀ i, (residualArcs G w ∩ blocks i).card ≤ k) :
    let α := efg n (totalEdgeWeight G w)
    ∃ F : Fin (k+1) → Finset (Fin n × Fin n),
      (∀ i, paidArcs G w ⊆ F i ∧ F i ⊆ paidArcs G w ∪ residualArcs G w ∧
        F i ⊆ positiveNonloopArcs G w ∧ IsIntegralEdgeCut G (F i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ F i).card : ℝ)/((k+1 : Nat) : ℝ) ≤ 2*(α : ℝ)*(w e : ℝ) := by
  classical
  let α := efg n (totalEdgeWeight G w)
  let P := paidArcs G w
  let R := residualArcs G w
  let C := constrainedArcs G w
  let S := positiveNonloopArcs G w
  let T := k+1
  let K (b : ι) := R ∩ blocks b
  let embedding (b : ι) : K b ↪ Fin n × Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let lift (b : ι) (Y : Finset (K b)) : Finset (Fin n × Fin n) := Y.map (embedding b)
  let project (b : ι) (X : Finset (Fin n × Fin n)) : Finset (K b) :=
    Finset.univ.filter fun e : K b => e.val ∈ X
  have constrained : R ⊆ C := residualArcs_subset G w
  have allowed : C ⊆ S := Finset.filter_subset _ _
  have lift_subset (b : ι) (Y : Finset (K b)) : lift b Y ⊆ K b := by
    intro e member
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp member
    exact i.property
  obtain ⟨p,supported,marginal⟩ := edge_law G w
  have positiveWeight {X : Finset (Fin n × Fin n)} (support : X ∈ p.support)
      {e : Fin n × Fin n} (picked : e ∈ X) : 0 < w e := by
    have point : 0 < (p X).toReal := ENNReal.toReal_pos ((p.mem_support_iff X).mp support) (p.apply_ne_top X)
    have mono : p.toOuterMeasure {X} ≤ p.toOuterMeasure {Y | e ∈ Y} :=
      p.toOuterMeasure.mono (by simpa using picked)
    rw [p.toOuterMeasure_apply_singleton X] at mono
    have finite : p.toOuterMeasure {Y | e ∈ Y} ≠ ∞ := by
      rw [p.toOuterMeasure_apply]
      exact p.tsum_coe_indicator_ne_top _
    have bounded := point.trans_le ((ENNReal.toReal_mono finite mono).trans (marginal e))
    by_contra! zero
    rw [le_antisymm zero bot_le] at bounded
    simp at bounded
  let Local (b : ι) (Y : Finset (K b)) : Prop :=
    ∀ s t, (s,t) ∈ edgeThresholdDemands G w → ∀ path : SimplePath G s t,
      Disjoint path.edges P → path.edges ∩ R ⊆ blocks b → ∃ e ∈ path.edges, e ∈ lift b Y
  have project_valid (b : ι) (X : Finset (Fin n × Fin n)) (support : X ∈ p.support) : Local b (project b X) := by
    obtain ⟨actual,cut⟩ := supported X support
    intro s t demand path avoids block
    obtain ⟨e,onPath,selected⟩ := cut s t demand path
    have inS : e ∈ S := Finset.mem_filter.mpr ⟨actual selected,path.edge_ne onPath,positiveWeight support selected⟩
    have inC : e ∈ C := by
      by_contra absent
      exact Finset.disjoint_left.mp avoids onPath (Finset.mem_sdiff.mpr ⟨inS,absent⟩)
    have inR : e ∈ R := mem_residualArcs.mpr ⟨inC,s,t,path,demand,avoids,onPath⟩
    have inK : e ∈ K b := Finset.mem_inter.mpr ⟨inR,block (Finset.mem_inter.mpr ⟨onPath,inR⟩)⟩
    have projected : (⟨e,inK⟩ : K b) ∈ project b X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,selected⟩
    exact ⟨e,onPath,Finset.mem_map.mpr ⟨⟨e,inK⟩,projected,rfl⟩⟩
  have localFamily (b : ι) : ∃ L : List (Finset (K b)), L.length = T ∧ (∀ Y ∈ L, Local b Y) ∧
      ∀ e : K b, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤
        2*(p.toOuterMeasure {X | e ∈ project b X}).toReal := by
    apply compact_law_exact_length p (project b) (Local b) (project_valid b)
    rw [Fintype.card_coe]
    exact Nat.add_le_add_right (few b) 1
  choose families length valid law using localFamily
  let blockCut (b : ι) (t : Fin T) := lift b ((families b).get (Fin.cast (length b).symm t))
  let F (t : Fin T) := P ∪ alignedFamily blockCut t
  refine ⟨F,?_,?_⟩
  · intro slot
    have inside : F slot ⊆ P ∪ R := by
      intro e found
      rcases Finset.mem_union.mp found with paid | cut
      · exact Finset.mem_union_left _ paid
      · obtain ⟨b,_,selected⟩ := Finset.mem_biUnion.mp cut
        exact Finset.mem_union_right _ (Finset.mem_inter.mp (lift_subset b _ selected)).1
    have eligible : P ∪ R ⊆ S := Finset.union_subset Finset.sdiff_subset (constrained.trans allowed)
    refine ⟨Finset.subset_union_left,inside,inside.trans eligible,?_⟩
    intro s t demand path
    by_cases avoids : Disjoint path.edges P
    · obtain ⟨b,block⟩ := covers s t demand path avoids
      let Y := (families b).get (Fin.cast (length b).symm slot)
      obtain ⟨e,onPath,selected⟩ := valid b Y (List.get_mem _ _) s t demand path avoids block
      exact ⟨e,onPath,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,selected⟩)⟩
    · obtain ⟨e,onPath,paid⟩ := Finset.not_disjoint_iff.mp avoids
      exact ⟨e,onPath,Finset.mem_union_left _ paid⟩
  · intro e
    have positive : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    by_cases paid : e ∈ P
    · obtain ⟨inS,unconstrained⟩ := Finset.mem_sdiff.mp paid
      have available : 1 ≤ 2*(α : ℝ)*(w e : ℝ) := le_of_not_gt fun low =>
        unconstrained (Finset.mem_filter.mpr ⟨inS,low⟩)
      apply le_trans _ available
      apply (div_le_iff₀ positive).mpr
      rw [one_mul]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [T])
    · by_cases hasBlock : ∃ b, e ∈ K b
      · obtain ⟨b,inK⟩ := hasBlock
        let index : K b := ⟨e,inK⟩
        have event (t : Fin T) : e ∈ F t ↔ index ∈ (families b).get (Fin.cast (length b).symm t) := by
          constructor
          · intro found
            obtain ⟨i,_,selected⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp found).resolve_left paid)
            have inOther := (Finset.mem_inter.mp (lift_subset i _ selected)).2
            have same : i = b := by
              by_contra different
              exact Finset.disjoint_left.mp (separate different) inOther (Finset.mem_inter.mp inK).2
            subst i
            exact (Finset.mem_map' (embedding b) (a := index)).mp selected
          · intro selected
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,
              (Finset.mem_map' (embedding b) (a := index)).mpr selected⟩)
        have measureEvent : {X | index ∈ project b X} = {X | e ∈ X} := by
          ext X
          simp [project,index]
        simp_rw [event]
        rw [frequency_get (families b) (length b) (fun Y => index ∈ Y)]
        have bounded := law b index
        rw [measureEvent] at bounded
        exact bounded.trans ((mul_le_mul_of_nonneg_left (marginal e) (by norm_num)).trans_eq (by ring))
      · have absent (t : Fin T) : e ∉ F t := fun found => by
          obtain ⟨b,_,selected⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp found).resolve_left paid)
          exact hasBlock ⟨b,lift_subset b _ selected⟩
        simp only [absent,Finset.filter_false,Finset.card_empty,Nat.cast_zero,zero_div]
        positivity

/-- A weak-component labelling after deletion of the paid arcs separates
all surviving paths. The horizon uses only the largest component's
residual coordinates. -/
theorem edge_uniform_at_original_residual_component_count {n k : Nat}
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {ι : Type} [Fintype ι] [DecidableEq ι] (label : Fin n → ι)
    (stays : ∀ ⦃s t⦄, G.Adj s t → (s,t) ∉ paidArcs G w → label s = label t)
    (few : ∀ j, ((residualArcs G w).filter fun e => label e.1 = j).card ≤ k) :
    let α := efg n (totalEdgeWeight G w)
    ∃ F : Fin (k+1) → Finset (Fin n × Fin n),
      (∀ i, paidArcs G w ⊆ F i ∧ F i ⊆ paidArcs G w ∪ residualArcs G w ∧
        F i ⊆ positiveNonloopArcs G w ∧ IsIntegralEdgeCut G (F i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ F i).card : ℝ)/((k+1 : Nat) : ℝ) ≤ 2*(α : ℝ)*(w e : ℝ) := by
  let blocks (j : ι) := (residualArcs G w).filter fun e => label e.1 = j
  apply edge_uniform_at_original_residual_block_count G w blocks
  · intro a b different
    apply Finset.disjoint_left.mpr
    intro e left right
    exact different ((Finset.mem_filter.mp left).2.symm.trans (Finset.mem_filter.mp right).2)
  · intro s t _ path avoids
    refine ⟨label s,?_⟩
    have same (i : Fin (path.edgeLength+1)) : label (path.vertex i) = label s := by
      induction i using Fin.induction with
      | zero => rw [path.source_eq]
      | succ i prior =>
        exact (stays (path.adjacent i) (Finset.disjoint_left.mp avoids (path.edgeAt_mem_edges i))).symm.trans prior
    intro e member
    obtain ⟨onPath,inResidual⟩ := Finset.mem_inter.mp member
    obtain ⟨i,rfl⟩ := (path.mem_edges e).mp onPath
    exact Finset.mem_filter.mpr ⟨inResidual,same i.castSucc⟩
  · intro j
    have contained : blocks j ⊆ residualArcs G w := Finset.filter_subset _ _
    rw [Finset.inter_eq_right.mpr contained]
    exact few j

end
end DirectedFlowCutGap.ShortUniformResidualBlocks
