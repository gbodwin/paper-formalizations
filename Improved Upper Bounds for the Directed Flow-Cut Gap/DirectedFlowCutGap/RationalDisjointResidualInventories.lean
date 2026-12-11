import DirectedFlowCutGap.RationalResidualComponentHorizon

/-! Optimize the short fixed-length cut inventory separately in each
residual component, then align the original-demand cuts. -/
namespace DirectedFlowCutGap.RationalDisjointResidualInventories

open scoped NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalShortUniformSearch (eligible eligible_value searchInventoryAtLength searchInventoryAtLength_of_witness
  orderedInventoryCount orderedInventoryCount_eq)
open RationalCertifiedShortUniformSearch (constraints)
open RationalCertifiedResidualUniform (certifiedPaid certifiedPaid_subset residualBound residualBound_subset edge_mem_residualBound_of_path)
open RationalResidualComponentHorizon (labels componentSize witness_of_componentSize)
open ShortUniformResidualBlocks (countP_ofFn_eq_card)
open HeavyResidualSurplusQuota (remove)
open ExactFlowCutGap (efg)

private def owner {n : Nat} (A : Adjacency n) (w : Weights n) (s : Fin n) : Fin n :=
  (labels A w)[s.val]

private def blockArcs {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : Finset (Edge n) :=
  (residualBound A w).filter fun e => owner A w e.1 = b

private def blockDemands {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : List (Edge n) :=
  (demands A w).filter fun e => decide (owner A w e.1 = b)

private def residual {n : Nat} (A : Adjacency n) (w : Weights n) : Adjacency n :=
  remove A (certifiedPaid A w)

private theorem residual_adj {n : Nat} {A : Adjacency n} {w : Weights n} {s t : Fin n} :
    (graph (residual A w)).Adj s t ↔ (graph A).Adj s t ∧ (s,t) ∉ certifiedPaid A w := by
  change (residual A w)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ (s,t) ∉ certifiedPaid A w
  simp [residual,remove]

private theorem owner_on_residual_path {n : Nat} {A : Adjacency n} {w : Weights n}
    {s t : Fin n} (path : SimplePath (graph (residual A w)) s t) (e : Edge n) (hit : e ∈ path.edges) :
    owner A w e.1 = owner A w s := by
  have same (i : Fin (path.edgeLength+1)) : owner A w (path.vertex i) = owner A w s := by
    induction i using Fin.induction with
    | zero => rw [path.source_eq]
    | succ i ih =>
      have adjacent := AutomaticWeakLabels.adjacent (residual A w) (path.adjacent i)
      exact adjacent.symm.trans ih
  obtain ⟨i,rfl⟩ := (path.mem_edges e).mp hit
  exact same i.castSucc

private def coordinates {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : List (Edge n) :=
  let arcs := blockArcs A w b
  (RetainedTapeInput.allPairs n).filter fun e => decide (e ∈ arcs)

private theorem coordinates_value {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (coordinates A w b).toFinset = blockArcs A w b := by
  ext e
  simp [coordinates,RetainedTapeInput.mem_allPairs]

private def checkCut {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool :=
  let reachable := (EdgeFactorSearchDomain.reachablePairs (remove A X)).toFinset
  decide (X ⊆ arcSet A) && D.all fun (s,t) => decide (s ≠ t ∧ (s,t) ∉ reachable)

private theorem checkCut_iff {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    checkCut A D X = true ↔ X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X {st | st ∈ D} := by
  have deleted : graph (remove A X) = edgeDeletedGraph (graph A) X := by
    ext s t
    change (remove A X)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ (s,t) ∉ X
    simp [remove]
  simp only [checkCut,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_toFinset,
    EdgeFactorSearchDomain.mem_reachablePairs,arcSet_value,IsIntegralEdgeCut]
  apply and_congr_right
  intro _
  constructor
  · intro valid s t demanded
    obtain ⟨distinct,absent⟩ := valid (s,t) demanded
    exact (edgeCutsPair_iff_edgeDeletedGraph _ _ _ _).mpr fun hasPath => absent ⟨distinct,deleted.symm ▸ hasPath⟩
  · rintro valid ⟨s,t⟩ demanded
    have cut := valid s t demanded
    have distinct : s ≠ t := fun same => by
      subst t
      exact not_edgeCutsPair_self _ _ _ cut
    exact ⟨distinct,fun found => (edgeCutsPair_iff_edgeDeletedGraph _ _ _ _).mp cut (deleted ▸ found.2)⟩

def blockCandidates {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : List (Finset (Edge n)) :=
  ((coordinates A w b).sublists.map List.toFinset).filter (checkCut (residual A w) (blockDemands A w b))

private theorem mem_blockCandidates {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n)
    (Y : Finset (Edge n)) : Y ∈ blockCandidates A w b ↔ Y ⊆ blockArcs A w b ∧
      Y ⊆ graphEdges (graph (residual A w)) ∧
        IsIntegralEdgeCut (graph (residual A w)) Y {st | st ∈ blockDemands A w b} := by
  simp only [blockCandidates,List.mem_filter,checkCut_iff]
  constructor
  · rintro ⟨listed,valid⟩
    obtain ⟨arcs,sub,rfl⟩ := List.mem_map.mp listed
    refine ⟨?_,valid⟩
    rw [← coordinates_value A w b]
    intro e member
    exact List.mem_toFinset.mpr ((List.mem_sublists.mp sub).subset (List.mem_toFinset.mp member))
  · rintro ⟨inside,valid⟩
    let arcs := (coordinates A w b).filter fun e => decide (e ∈ Y)
    have same : arcs.toFinset = Y := by
      ext e
      rw [← coordinates_value A w b] at inside
      simp only [arcs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun member => ⟨List.mem_toFinset.mp (inside member),member⟩⟩
    exact ⟨List.mem_map.mpr ⟨arcs,List.mem_sublists.mpr List.filter_sublist,same⟩,valid⟩

private theorem blockEligible {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    blockArcs A w b ⊆ eligible A w := (Finset.filter_subset _ _).trans
      ((residualBound_subset A w).trans (Finset.filter_subset _ _))

theorem blockCandidates_length_le {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockCandidates A w b).length ≤ 2^(blockArcs A w b).card := by
  have distinct : (coordinates A w b).Nodup := (RetainedTapeInput.allPairs_nodup n).filter _
  have count := (List.toFinset_card_of_nodup distinct).symm.trans (congrArg Finset.card (coordinates_value A w b))
  unfold blockCandidates
  exact (List.length_filter_le _ _).trans_eq (by rw [List.length_map,List.length_sublists,count])

private theorem project_mem_blockCandidates {n : Nat} (A : Adjacency n) (w : Weights n)
    (b : Fin n) {X : Finset (Edge n)} (good : Good A w X) (allowed : X ⊆ eligible A w) :
    X ∩ blockArcs A w b ∈ blockCandidates A w b := by
  refine (mem_blockCandidates A w b _).mpr ⟨Finset.inter_subset_right,?_,?_⟩
  · intro e member
    obtain ⟨selected,block⟩ := Finset.mem_inter.mp member
    have unpaid := residualBound_subset A w (Finset.mem_filter.mp block).1
    have notPaid : e ∉ certifiedPaid A w := fun paid => (Finset.mem_sdiff.mp paid).2 unpaid
    exact (mem_graphEdges _ _).mpr (residual_adj.mpr ⟨(mem_graphEdges _ _).mp (good.1 selected),notPaid⟩)
  · intro s t requested path
    have listed := List.mem_filter.mp requested
    have ownerSource : owner A w s = b := of_decide_eq_true listed.2
    let original := path.changeGraph fun i => (residual_adj.mp (path.adjacent i)).1
    have avoids : original.EdgeAvoids (certifiedPaid A w) := fun e onPath =>
      (residual_adj.mp (path.edge_adj (by simpa only [original,SimplePath.changeGraph_edges] using onPath))).2
    obtain ⟨e,onOriginal,inX⟩ := good.2 s t listed.1 original
    have onPath : e ∈ path.edges := by simpa only [original,SimplePath.changeGraph_edges] using onOriginal
    have unpaid : e ∈ constraints A w := by
      by_contra missing
      exact avoids e onOriginal (Finset.mem_sdiff.mpr ⟨allowed inX,missing⟩)
    have bounded := edge_mem_residualBound_of_path A w listed.1 original avoids onOriginal unpaid
    exact ⟨e,onPath,Finset.mem_inter.mpr ⟨inX,Finset.mem_filter.mpr
      ⟨bounded,(owner_on_residual_path path e onPath).trans ownerSource⟩⟩⟩

def blockSearch {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : Option (List (Finset (Edge n))) :=
  searchInventoryAtLength A w (blockCandidates A w b) (componentSize A w+1)

theorem blockSearch_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    ∃ L, blockSearch A w b = some L ∧ L.length = T ∧
      (∀ X ∈ L, X ∈ blockCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  obtain ⟨L,length,valid,marginal⟩ := witness_of_componentSize A w
  let project (X : Finset (Edge n)) := X ∩ blockArcs A w b
  have projected (Y : Finset (Edge n)) (member : Y ∈ L.map project) : Y ∈ blockCandidates A w b := by
    obtain ⟨X,inList,rfl⟩ := List.mem_map.mp member
    exact project_mem_blockCandidates A w b (valid X inList).1 (valid X inList).2
  have score (e : Edge n) (_ : e ∈ eligible A w) :
      ((L.map project).countP (fun X => decide (e ∈ X)) : ℝ)/((L.map project).length : ℝ) ≤
        2*(α : ℝ)*(weights w e : ℝ) := by
    have fewer : (L.map project).countP (fun X => decide (e ∈ X)) ≤ L.countP (fun X => decide (e ∈ X)) := by
      rw [List.countP_map]
      apply List.countP_mono_left
      intro X _ selected
      exact decide_eq_true (Finset.mem_inter.mp (of_decide_eq_true selected)).1
    rw [List.length_map]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr fewer) (by positivity)).trans (marginal e)
  exact searchInventoryAtLength_of_witness (a := α) A w (blockCandidates A w b) (L.map project)
    (by simpa only [List.length_map] using length)
    (fun Y found => ((mem_blockCandidates A w b Y).mp found).1.trans (blockEligible A w b)) projected score

private theorem found {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockSearch A w b).isSome := by
  obtain ⟨L,result,_⟩ := blockSearch_spec A w b
  exact Option.isSome_of_eq_some result

def blockCuts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : List (Finset (Edge n)) :=
  (blockSearch A w b).get (found A w b)

theorem blockCuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := blockCuts A w b
    L.length = T ∧ (∀ X ∈ L, X ∈ blockCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨L,result,spec⟩ := blockSearch_spec A w b
  have chosen : blockCuts A w b = L := Option.get_of_eq_some _ result
  simpa only [chosen] using spec

private theorem blockSize_le {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockArcs A w b).card ≤ componentSize A w :=
  Finset.le_sup (f := fun i : Fin n => (blockArcs A w i).card) (Finset.mem_univ b)

def familyCount {n : Nat} (A : Adjacency n) (w : Weights n) : Nat :=
  ∑ b : Fin n, (blockCandidates A w b).length^(componentSize A w+1)

theorem familyCount_eq {n : Nat} (A : Adjacency n) (w : Weights n) :
    familyCount A w = ∑ b : Fin n, orderedInventoryCount (blockCandidates A w b) (componentSize A w+1) := by
  simp only [familyCount,orderedInventoryCount_eq]

theorem familyCount_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    let c := componentSize A w
    familyCount A w ≤ n*(2^c)^(c+1) := by
  let c := componentSize A w
  have each (b : Fin n) : orderedInventoryCount (blockCandidates A w b) (c+1) ≤ (2^c)^(c+1) := by
    rw [orderedInventoryCount_eq]
    exact Nat.pow_le_pow_left ((blockCandidates_length_le A w b).trans
      (Nat.pow_le_pow_right (by decide) (blockSize_le A w b))) _
  rw [familyCount_eq]
  calc
    _ ≤ ∑ _ : Fin n, (2^c)^(c+1) := Finset.sum_le_sum fun b _ => each b
    _ = _ := by simp [c]

private def blockAt {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n)
    (i : Fin (componentSize A w+1)) : Finset (Edge n) :=
  (blockCuts A w b).get (Fin.cast (blockCuts_spec A w b).1.symm i)

private theorem blockAt_scope {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n)
    (i : Fin (componentSize A w+1)) : blockAt A w b i ∈ blockCandidates A w b :=
  (blockCuts_spec A w b).2.1 _ (List.get_mem _ _)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let T := componentSize A w+1
  let slots (b : Fin n) : Vector (Finset (Edge n)) T :=
    let selected := blockCuts A w b
    Vector.ofFn fun i => selected.get (Fin.cast (blockCuts_spec A w b).1.symm i)
  let plans := Vector.ofFn slots
  let fixed := certifiedPaid A w
  List.ofFn fun (i : Fin T) => fixed ∪ Finset.univ.biUnion fun b : Fin n => plans[b.val][i.val]

private theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    cuts A w = List.ofFn fun i : Fin (componentSize A w+1) =>
      certifiedPaid A w ∪ Finset.univ.biUnion (fun b : Fin n => blockAt A w b i) := by
  simp only [cuts,Vector.getElem_ofFn,blockAt]

private theorem ofFn_get_length {C : Type} (xs : List C) {T : Nat} (size : xs.length = T) :
    (List.ofFn (fun i : Fin T => xs.get (Fin.cast size.symm i))) = xs := by
  subst T
  exact List.ofFn_get xs

/-- Keep original demand validity and the exact factor-two marginal bound
while enumerating each component's inventory separately. -/
theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := cuts A w
    L.length = T ∧ (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  let T := componentSize A w+1
  let P := certifiedPaid A w
  let family (i : Fin T) := P ∪ Finset.univ.biUnion (fun b : Fin n => blockAt A w b i)
  have admissible (b : Fin n) (i : Fin T) := (mem_blockCandidates A w b _).mp (blockAt_scope A w b i)
  have paidEligible : P ⊆ eligible A w := Finset.sdiff_subset
  have actual : eligible A w ⊆ graphEdges (graph A) := by
    rw [eligible_value]
    exact Finset.filter_subset _ _
  change (cuts A w).length = T ∧ _
  rw [cuts_value]
  refine ⟨List.length_ofFn,?_,?_⟩
  · intro X occurs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp occurs
    have allowed : family i ⊆ eligible A w := by
      intro e found
      rcases Finset.mem_union.mp found with paid | remaining
      · exact paidEligible paid
      · obtain ⟨b,_,selected⟩ := Finset.mem_biUnion.mp remaining
        exact blockEligible A w b ((admissible b i).1 selected)
    refine ⟨⟨allowed.trans actual,?_⟩,allowed⟩
    intro s t demand path
    by_cases hit : ∃ e ∈ path.edges, e ∈ P
    · obtain ⟨e,onPath,paid⟩ := hit
      exact ⟨e,onPath,Finset.mem_union_left _ paid⟩
    · have avoids : path.EdgeAvoids P := fun e there paid => hit ⟨e,there,paid⟩
      let surviving := path.changeGraph fun i => residual_adj.mpr ⟨path.adjacent i,avoids _ (path.edgeAt_mem_edges i)⟩
      let b := owner A w s
      have localDemand : (s,t) ∈ blockDemands A w b := List.mem_filter.mpr ⟨demand,decide_eq_true rfl⟩
      obtain ⟨e,there,cut⟩ := (admissible b i).2.2 s t localDemand surviving
      exact ⟨e,by simpa only [surviving,SimplePath.changeGraph_edges] using there,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,cut⟩)⟩
  · intro e
    have positive : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [countP_ofFn_eq_card family (fun X => e ∈ X)]
    by_cases paid : e ∈ P
    · obtain ⟨supported,unconstrained⟩ := Finset.mem_sdiff.mp (certifiedPaid_subset A w paid)
      have weight := (originalWeight_eq A w e).trans
        (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp (actual (paidEligible paid))))
      have same : (originalWeight A w e : ℝ) = (weights w e : ℝ) :=
        congrArg (fun r : ℝ≥0 => (r : ℝ)) weight
      rw [same]
      have allowance : 1 ≤ 2*(α : ℝ)*(weights w e : ℝ) := le_of_not_gt fun low =>
        unconstrained (Finset.mem_filter.mpr ⟨supported,low⟩)
      apply le_trans _ allowance
      apply (div_le_iff₀ positive).mpr
      rw [one_mul]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [T])
    · let b := owner A w e.1
      have event (i : Fin T) : e ∈ family i ↔ e ∈ blockAt A w b i := by
        constructor
        · intro found
          obtain ⟨j,_,selected⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp found).resolve_left paid)
          have identifies : b = j := (Finset.mem_filter.mp ((admissible j i).1 selected)).2
          exact identifies.symm ▸ selected
        · intro selected
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,selected⟩)
      simp_rw [event]
      rw [← countP_ofFn_eq_card (blockAt A w b) (fun X => e ∈ X)]
      change ((List.ofFn (fun i : Fin T => (blockCuts A w b).get (Fin.cast (blockCuts_spec A w b).1.symm i))).countP
        (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ _
      rw [ofFn_get_length (blockCuts A w b) (blockCuts_spec A w b).1]
      exact (blockCuts_spec A w b).2.2 e

end DirectedFlowCutGap.RationalDisjointResidualInventories
