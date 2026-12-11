import DirectedFlowCutGap.RationalResidualComponentHorizon
import DirectedFlowCutGap.MeasuredMinimalInventoryCuts
import DirectedFlowCutGap.MinimalInventoryAntichain

/-! Optimize the short fixed-length cut inventory separately in each
residual component, then align the original-demand cuts. -/
namespace DirectedFlowCutGap.RationalDisjointResidualInventories

open scoped NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalShortUniformSearch (eligible eligible_value loss loss_eq_of_counts loss_le_of_marginals marginal_of_loss_le
  orderedInventoryCount orderedInventoryCount_eq searchInventoryAtLength searchInventoryAtLength_of_witness)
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

private def present {n : Nat} (axis : List (Edge n)) (X : Finset (Edge n)) (i : Fin axis.length) : Bool :=
  decide (axis.get i ∈ X)

private theorem column_score {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n)
    {L R : List (Finset (Edge n))} (length : L.length = R.length)
    (left : ∀ X ∈ L, X ∈ blockCandidates A w b) (right : ∀ X ∈ R, X ∈ blockCandidates A w b)
    (same : UniformInventorySignatures.signature (present (coordinates A w b)) L =
      UniformInventorySignatures.signature (present (coordinates A w b)) R) : loss A w L = loss A w R := by
  apply loss_eq_of_counts A w length
  intro e _
  by_cases coordinate : e ∈ coordinates A w b
  · obtain ⟨i,read⟩ := List.mem_iff_get.mp coordinate
    have count := congrArg (fun v : Vector Nat (coordinates A w b).length => v[i.val]) same
    simpa only [UniformInventorySignatures.signature,Vector.getElem_ofFn,present,read] using count
  · have absent (X : Finset (Edge n)) (listed : X ∈ blockCandidates A w b) : e ∉ X := fun hit => by
      have within := ((mem_blockCandidates A w b X).mp listed).1 hit
      rw [← coordinates_value A w b] at within
      exact coordinate (List.mem_toFinset.mp within)
    have leftZero : L.countP (fun X => decide (e ∈ X)) = 0 := List.countP_eq_zero.mpr
      (fun X member picked => absent X (left X member) (of_decide_eq_true picked))
    have rightZero : R.countP (fun X => decide (e ∈ X)) = 0 := List.countP_eq_zero.mpr
      (fun X member picked => absent X (right X member) (of_decide_eq_true picked))
    exact leftZero.trans rightZero.symm

def blockStates {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) (T : Nat) : List (List (Finset (Edge n))) :=
  let axis := coordinates A w b
  let candidates := blockCandidates A w b
  UniformInventorySignatures.states (present axis) candidates T

theorem blockStates_length_le {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) (T : Nat) :
    (blockStates A w b T).length ≤ (T+1)^(blockArcs A w b).card := by
  have distinct : (coordinates A w b).Nodup := (RetainedTapeInput.allPairs_nodup n).filter _
  have count := (List.toFinset_card_of_nodup distinct).symm.trans (congrArg Finset.card (coordinates_value A w b))
  rw [← count]
  exact UniformInventorySignatures.states_length_le _ _ _

def blockSearchByCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : Option (List (Finset (Edge n))) :=
  let axis := coordinates A w b
  let candidates := blockCandidates A w b
  UniformInventorySignatures.minimize (present axis) candidates (componentSize A w+1) (loss A w)

private theorem projectedWitness {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    ∃ L : List (Finset (Edge n)), L.length = T ∧ (∀ X ∈ L, X ∈ blockCandidates A w b) ∧
      ∀ e ∈ eligible A w, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(weights w e : ℝ) := by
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
  exact ⟨L.map project,by simpa only [List.length_map] using length,projected,score⟩

def blockSearch {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : Option (List (Finset (Edge n))) :=
  searchInventoryAtLength A w (blockCandidates A w b) (componentSize A w+1)

theorem blockSearch_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    ∃ L, blockSearch A w b = some L ∧ L.length = T ∧
      (∀ X ∈ L, X ∈ blockCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  obtain ⟨R,length,projected,score⟩ := projectedWitness A w b
  exact searchInventoryAtLength_of_witness (a := α) A w (blockCandidates A w b) R length
    (fun Y found => ((mem_blockCandidates A w b Y).mp found).1.trans (blockEligible A w b)) projected score

theorem blockSearchByCounts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    ∃ L, blockSearchByCounts A w b = some L ∧ L.length = T ∧
      (∀ X ∈ L, X ∈ blockCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  obtain ⟨R,length,projected,score⟩ := projectedWitness A w b
  have sameScore (Q R : List (Finset (Edge n)))
      (inStates : Q ∈ blockStates A w b (componentSize A w+1)) (len : R.length = componentSize A w+1)
      (right : ∀ X ∈ R, X ∈ blockCandidates A w b)
      (same : UniformInventorySignatures.signature (present (coordinates A w b)) Q =
        UniformInventorySignatures.signature (present (coordinates A w b)) R) : loss A w Q = loss A w R := by
    have q := UniformInventorySignatures.states_sound (present (coordinates A w b)) (blockCandidates A w b) _ inStates
    exact column_score A w b (q.1.trans len.symm) q.2 right same
  obtain ⟨Y,found,exactLength,all,minimal⟩ := UniformInventorySignatures.minimize_spec (present (coordinates A w b))
    (blockCandidates A w b) (loss A w) sameScore length projected
  have bound := minimal.trans (loss_le_of_marginals (a := α) A w R score)
  have eligibleY (X : Finset (Edge n)) (member : X ∈ Y) : X ⊆ eligible A w :=
    ((mem_blockCandidates A w b X).mp (all X member)).1.trans (blockEligible A w b)
  refine ⟨Y,found,exactLength,all,fun e => ?_⟩
  simpa only [exactLength] using marginal_of_loss_le A w eligibleY bound e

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

private theorem foundByCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockSearchByCounts A w b).isSome := by
  obtain ⟨L,result,_⟩ := blockSearchByCounts_spec A w b
  exact Option.isSome_of_eq_some result

def blockCutsByCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) : List (Finset (Edge n)) :=
  (blockSearchByCounts A w b).get (foundByCounts A w b)

theorem blockCutsByCounts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := blockCutsByCounts A w b
    L.length = T ∧ (∀ X ∈ L, X ∈ blockCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨L,result,spec⟩ := blockSearchByCounts_spec A w b
  have chosen : blockCutsByCounts A w b = L := Option.get_of_eq_some _ result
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

theorem blockStates_final_length_le {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let c := componentSize A w
    (blockStates A w b (c+1)).length ≤ (c+2)^c := by
  let c := componentSize A w
  exact (blockStates_length_le A w b (c+1)).trans
    (Nat.pow_le_pow_right (by positivity) (blockSize_le A w b))

private def blockAt {n T : Nat} (select : Fin n → List (Finset (Edge n)))
    (length : ∀ b, (select b).length = T) (b : Fin n) (i : Fin T) : Finset (Edge n) :=
  (select b).get (Fin.cast (length b).symm i)

private def align {n T : Nat} (P : Finset (Edge n)) (select : Fin n → List (Finset (Edge n)))
    (length : ∀ b, (select b).length = T) : List (Finset (Edge n)) :=
  let slots (b : Fin n) : Vector (Finset (Edge n)) T :=
    let selected := select b
    Vector.ofFn fun i => selected.get (Fin.cast (length b).symm i)
  let plans := Vector.ofFn slots
  List.ofFn fun (i : Fin T) => P ∪ Finset.univ.biUnion fun b : Fin n => plans[b.val][i.val]

private theorem align_value {n T : Nat} (P : Finset (Edge n)) (select : Fin n → List (Finset (Edge n)))
    (length : ∀ b, (select b).length = T) :
    align P select length = List.ofFn fun i : Fin T =>
      P ∪ Finset.univ.biUnion (fun b : Fin n => blockAt select length b i) := by
  simp only [align,Vector.getElem_ofFn,blockAt]

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  align (certifiedPaid A w) (blockCuts A w) (fun b => (blockCuts_spec A w b).1)

def cutsByCounts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  align (certifiedPaid A w) (blockCutsByCounts A w) (fun b => (blockCutsByCounts_spec A w b).1)

private theorem ofFn_get_length {C : Type} (xs : List C) {T : Nat} (size : xs.length = T) :
    (List.ofFn (fun i : Fin T => xs.get (Fin.cast size.symm i))) = xs := by
  subst T
  exact List.ofFn_get xs

private theorem align_spec {n T : Nat} (A : Adjacency n) (w : Weights n) (positiveT : 0 < T)
    (select : Fin n → List (Finset (Edge n))) (length : ∀ b, (select b).length = T)
    (admitted : ∀ b X, X ∈ select b → X ∈ blockCandidates A w b)
    (marginal : ∀ b e, ((select b).countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤
      2*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ)) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let L := align (certifiedPaid A w) select length
    L.length = T ∧ (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  let P := certifiedPaid A w
  let family (i : Fin T) := P ∪ Finset.univ.biUnion (fun b : Fin n => blockAt select length b i)
  have admissible (b : Fin n) (i : Fin T) :=
    (mem_blockCandidates A w b (blockAt select length b i)).mp
      (admitted b _ (List.get_mem _ (Fin.cast (length b).symm i)))
  have paidEligible : P ⊆ eligible A w := Finset.sdiff_subset
  have actual : eligible A w ⊆ graphEdges (graph A) := by
    rw [eligible_value]
    exact Finset.filter_subset _ _
  change (align P select length).length = T ∧ _
  rw [align_value]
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
    have positive : 0 < (T : ℝ) := Nat.cast_pos.mpr positiveT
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
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    · let b := owner A w e.1
      have event (i : Fin T) : e ∈ family i ↔ e ∈ blockAt select length b i := by
        constructor
        · intro found
          obtain ⟨j,_,selected⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp found).resolve_left paid)
          have identifies : b = j := (Finset.mem_filter.mp ((admissible j i).1 selected)).2
          exact identifies.symm ▸ selected
        · intro selected
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,selected⟩)
      simp_rw [event]
      rw [← countP_ofFn_eq_card (blockAt select length b) (fun X => e ∈ X)]
      change ((List.ofFn (fun i : Fin T => (select b).get (Fin.cast (length b).symm i))).countP
        (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ _
      rw [ofFn_get_length (select b) (length b)]
      exact marginal b e

/-- Keep original demand validity and the exact factor-two marginal bound
while enumerating each component's inventory separately. -/
theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := cuts A w
    L.length = T ∧ (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  exact align_spec A w (Nat.succ_pos _) (blockCuts A w) (fun b => (blockCuts_spec A w b).1)
    (fun b => (blockCuts_spec A w b).2.1) (fun b => (blockCuts_spec A w b).2.2)

theorem cutsByCounts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := cutsByCounts A w
    L.length = T ∧ (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  exact align_spec A w (Nat.succ_pos _) (blockCutsByCounts A w) (fun b => (blockCutsByCounts_spec A w b).1)
    (fun b => (blockCutsByCounts_spec A w b).2.1) (fun b => (blockCutsByCounts_spec A w b).2.2)

def blockSearchByMeasuredCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    Option (List (Finset (Edge n))) × Nat :=
  let axis := coordinates A w b
  let candidates := blockCandidates A w b
  MeasuredInventoryStates.minimize (present axis) candidates (componentSize A w+1) (loss A w)

theorem blockSearchByMeasuredCounts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    ∃ L, (blockSearchByMeasuredCounts A w b).1 = some L ∧ L.length = T ∧
      (∀ X ∈ L, X ∈ blockCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  let presentAt := present (coordinates A w b)
  let inventory := blockCandidates A w b
  obtain ⟨R,length,projected,score⟩ := projectedWitness A w b
  have sameScore (Q R : List (Finset (Edge n)))
      (inStates : Q ∈ (MeasuredInventoryStates.states presentAt inventory (componentSize A w+1)).1)
      (len : R.length = componentSize A w+1) (right : ∀ X ∈ R, X ∈ inventory)
      (same : UniformInventorySignatures.signature presentAt Q =
        UniformInventorySignatures.signature presentAt R) : loss A w Q = loss A w R := by
    have q := (MeasuredInventoryStates.states_spec presentAt inventory _).1 Q inStates
    exact column_score A w b (q.1.trans len.symm) q.2 right same
  obtain ⟨Y,found,exactLength,all,minimal⟩ := MeasuredInventoryStates.minimize_spec presentAt inventory
    (loss A w) sameScore length projected
  have bound := minimal.trans (loss_le_of_marginals (a := α) A w R score)
  have eligibleY (X : Finset (Edge n)) (member : X ∈ Y) : X ⊆ eligible A w :=
    ((mem_blockCandidates A w b X).mp (all X member)).1.trans (blockEligible A w b)
  refine ⟨Y,found,exactLength,all,fun e => ?_⟩
  simpa only [exactLength] using marginal_of_loss_le A w eligibleY bound e

private theorem foundByMeasuredCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockSearchByMeasuredCounts A w b).1.isSome := by
  obtain ⟨L,result,_⟩ := blockSearchByMeasuredCounts_spec A w b
  exact Option.isSome_of_eq_some result

private def blockMeasuredCuts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    List (Finset (Edge n)) × Nat :=
  let result := blockSearchByMeasuredCounts A w b
  (result.1.get (foundByMeasuredCounts A w b),result.2)

private theorem blockMeasuredCuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := (blockMeasuredCuts A w b).1
    L.length = T ∧ (∀ X ∈ L, X ∈ blockCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨L,result,spec⟩ := blockSearchByMeasuredCounts_spec A w b
  have chosen : (blockMeasuredCuts A w b).1 = L := Option.get_of_eq_some _ result
  simpa only [chosen] using spec

/-- Build original-demand cuts and return the recorded binary count-key fee. -/
def cutsByMeasuredCounts {n : Nat} (A : Adjacency n) (w : Weights n) :
    List (Finset (Edge n)) × Nat :=
  let plans := Vector.ofFn (blockMeasuredCuts A w)
  (align (T := componentSize A w+1) (certifiedPaid A w) (fun (b : Fin n) => plans[b.val].1)
    (fun b => by simpa only [plans,Vector.getElem_ofFn] using (blockMeasuredCuts_spec A w b).1),
    (plans.toList.map Prod.snd).sum)

theorem cutsByMeasuredCounts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := (cutsByMeasuredCounts A w).1
    L.length = T ∧ (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  simpa only [cutsByMeasuredCounts,Vector.getElem_ofFn] using
    align_spec A w (Nat.succ_pos _) (fun b => (blockMeasuredCuts A w b).1)
      (fun b => (blockMeasuredCuts_spec A w b).1) (fun b => (blockMeasuredCuts_spec A w b).2.1)
      (fun b => (blockMeasuredCuts_spec A w b).2.2)

theorem cutsByMeasuredCounts_steps_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    let T := componentSize A w+1
    (cutsByMeasuredCounts A w).2 ≤ ∑ b : Fin n, T*MeasuredInventoryStates.roundBudget
      (coordinates A w b).length ((blockCandidates A w b).length*T^(coordinates A w b).length) T := by
  simp only [cutsByMeasuredCounts,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  exact Finset.sum_le_sum fun b _ =>
    MeasuredInventoryStates.states_steps_le (present (coordinates A w b)) (blockCandidates A w b) _

def blockSearchByCachedCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    Option (List (Finset (Edge n))) × Nat :=
  let selected := CachedInventoryStates.families (present (coordinates A w b)) (blockCandidates A w b)
    (componentSize A w+1)
  (selected.1.minOn? (loss A w),selected.2)

theorem blockSearchByCachedCounts_value {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockSearchByCachedCounts A w b).1 = (blockSearchByMeasuredCounts A w b).1 := by
  simp only [blockSearchByCachedCounts,blockSearchByMeasuredCounts,CachedInventoryStates.families_value,
    MeasuredInventoryStates.minimize]

private def blockCachedCuts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    List (Finset (Edge n)) × Nat :=
  let result := blockSearchByCachedCounts A w b
  (result.1.get (by rw [blockSearchByCachedCounts_value]; exact foundByMeasuredCounts A w b),result.2)

private theorem blockCachedCuts_value {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockCachedCuts A w b).1 = (blockMeasuredCuts A w b).1 := by
  unfold blockCachedCuts blockMeasuredCuts
  exact Option.get_congr (blockSearchByCachedCounts_value A w b)

def cutsByCachedCounts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let plans := Vector.ofFn (blockCachedCuts A w)
  (align (T := componentSize A w+1) (certifiedPaid A w) (fun (b : Fin n) => plans[b.val].1)
    (fun b => by simpa only [plans,Vector.getElem_ofFn,blockCachedCuts_value] using (blockMeasuredCuts_spec A w b).1),
    (plans.toList.map Prod.snd).sum)

private theorem align_congr {n T : Nat} (paid : Finset (Edge n))
    {first second : Fin n → List (Finset (Edge n))}
    (equal : first = second) (lengthFirst : ∀ b, (first b).length = T)
    (lengthSecond : ∀ b, (second b).length = T) :
    align paid first lengthFirst = align paid second lengthSecond := by
  subst second
  rfl

theorem cutsByCachedCounts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cutsByCachedCounts A w).1 = (cutsByMeasuredCounts A w).1 := by
  unfold cutsByCachedCounts cutsByMeasuredCounts
  apply align_congr
  · funext b
    simp only [Vector.getElem_ofFn,blockCachedCuts_value]
  · intro b
    simpa only [Vector.getElem_ofFn,blockCachedCuts_value] using (blockMeasuredCuts_spec A w b).1
  · intro b
    simpa only [Vector.getElem_ofFn] using (blockMeasuredCuts_spec A w b).1

theorem cutsByCachedCounts_steps_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    let T := componentSize A w+1
    (cutsByCachedCounts A w).2 ≤ ∑ b : Fin n, T*CachedInventoryStates.roundBudget
      (coordinates A w b).length ((blockCandidates A w b).length*T^(coordinates A w b).length) T := by
  simp only [cutsByCachedCounts,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  exact Finset.sum_le_sum fun b _ =>
    CachedInventoryStates.families_steps_le (present (coordinates A w b)) (blockCandidates A w b) _

def blockSearchByTrieCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    Option (List (Finset (Edge n))) × Nat :=
  let selected := CachedInventoryStates.trieFamilies (present (coordinates A w b)) (blockCandidates A w b)
    (componentSize A w+1)
  (selected.1.minOn? (loss A w),selected.2)

theorem blockSearchByTrieCounts_value {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockSearchByTrieCounts A w b).1 = (blockSearchByCachedCounts A w b).1 := by
  simp only [blockSearchByTrieCounts,blockSearchByCachedCounts,CachedInventoryStates.trieFamilies_value]

private def blockTrieCuts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    List (Finset (Edge n)) × Nat :=
  let result := blockSearchByTrieCounts A w b
  (result.1.get (by
    rw [blockSearchByTrieCounts_value,blockSearchByCachedCounts_value]
    exact foundByMeasuredCounts A w b),result.2)

private theorem blockTrieCuts_value {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockTrieCuts A w b).1 = (blockMeasuredCuts A w b).1 := by
  unfold blockTrieCuts blockMeasuredCuts
  exact Option.get_congr ((blockSearchByTrieCounts_value A w b).trans (blockSearchByCachedCounts_value A w b))

def cutsByTrieCounts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let plans := Vector.ofFn (blockTrieCuts A w)
  (align (T := componentSize A w+1) (certifiedPaid A w) (fun (b : Fin n) => plans[b.val].1)
    (fun b => by simpa only [plans,Vector.getElem_ofFn,blockTrieCuts_value] using (blockMeasuredCuts_spec A w b).1),
    (plans.toList.map Prod.snd).sum)

theorem cutsByTrieCounts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cutsByTrieCounts A w).1 = (cutsByCachedCounts A w).1 := by
  unfold cutsByTrieCounts cutsByCachedCounts
  apply align_congr
  · funext b
    simp only [Vector.getElem_ofFn,blockTrieCuts_value,blockCachedCuts_value]
  · intro b
    simpa only [Vector.getElem_ofFn,blockTrieCuts_value] using (blockMeasuredCuts_spec A w b).1
  · intro b
    simpa only [Vector.getElem_ofFn,blockCachedCuts_value] using (blockMeasuredCuts_spec A w b).1

theorem cutsByTrieCounts_steps_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    let T := componentSize A w+1
    (cutsByTrieCounts A w).2 ≤ ∑ b : Fin n, T*CachedInventoryStates.trieRoundBudget
      (coordinates A w b).length ((blockCandidates A w b).length*T^(coordinates A w b).length) T := by
  simp only [cutsByTrieCounts,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  exact Finset.sum_le_sum fun b _ =>
    CachedInventoryStates.trieFamilies_steps_le (present (coordinates A w b)) (blockCandidates A w b) _

def blockMinimalCandidates {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    List (Finset (Edge n)) := MinimalInventoryCuts.keep (blockCandidates A w b)

theorem blockMinimalCandidates_length_le {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockMinimalCandidates A w b).length ≤ (blockCandidates A w b).length :=
  MinimalInventoryCuts.keep_length_le _

def blockSearchByMinimalCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    Option (List (Finset (Edge n))) × Nat :=
  let selected := CachedInventoryStates.trieFamilies (present (coordinates A w b)) (blockMinimalCandidates A w b)
    (componentSize A w+1)
  (selected.1.minOn? (loss A w),selected.2)

theorem blockSearchByMinimalCounts_minimum {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n)
    {R : List (Finset (Edge n))} (length : R.length = componentSize A w+1)
    (admitted : ∀ X ∈ R, X ∈ blockCandidates A w b) :
    ∃ L, (blockSearchByMinimalCounts A w b).1 = some L ∧ L.length = componentSize A w+1 ∧
      (∀ X ∈ L, X ∈ blockMinimalCandidates A w b) ∧ loss A w L ≤ loss A w R := by
  let presentAt := present (coordinates A w b)
  let inventory := blockMinimalCandidates A w b
  obtain ⟨small,sameLength,smallIn,less⟩ := MinimalInventoryCuts.family_exists (blockCandidates A w b) R admitted
  have validSmall {X : Finset (Edge n)} (member : X ∈ inventory) : X ∈ blockCandidates A w b :=
    MinimalInventoryCuts.keep_subset _ member
  have sameScore (Q S : List (Finset (Edge n)))
      (inStates : Q ∈ (MeasuredInventoryStates.states presentAt inventory (componentSize A w+1)).1)
      (len : S.length = componentSize A w+1) (right : ∀ X ∈ S, X ∈ inventory)
      (same : UniformInventorySignatures.signature presentAt Q =
        UniformInventorySignatures.signature presentAt S) : loss A w Q = loss A w S := by
    have q := (MeasuredInventoryStates.states_spec presentAt inventory _).1 Q inStates
    exact column_score A w b (q.1.trans len.symm)
      (fun X found => validSmall (q.2 X found)) (fun X found => validSmall (right X found)) same
  obtain ⟨Y,found,exactLength,all,minimal⟩ := MeasuredInventoryStates.minimize_spec presentAt inventory
    (loss A w) sameScore (sameLength.trans length) smallIn
  have selected : (blockSearchByMinimalCounts A w b).1 = some Y := by
    simpa only [blockSearchByMinimalCounts,CachedInventoryStates.trieFamilies_value,CachedInventoryStates.families_value,MeasuredInventoryStates.minimize]
      using found
  exact ⟨Y,selected,exactLength,all,minimal.trans (MinimalInventoryCuts.rational_loss_le_of_counts A w sameLength less)⟩

theorem blockSearchByMinimalCounts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    ∃ L, (blockSearchByMinimalCounts A w b).1 = some L ∧ L.length = T ∧
      (∀ X ∈ L, X ∈ blockMinimalCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  obtain ⟨R,length,admitted,score⟩ := projectedWitness A w b
  obtain ⟨Y,found,exactLength,all,minimal⟩ := blockSearchByMinimalCounts_minimum A w b length admitted
  have bound := minimal.trans (loss_le_of_marginals (a := α) A w R score)
  have eligibleY (X : Finset (Edge n)) (member : X ∈ Y) : X ⊆ eligible A w :=
    ((mem_blockCandidates A w b X).mp (MinimalInventoryCuts.keep_subset _ (all X member))).1.trans
       (blockEligible A w b)
  refine ⟨Y,found,exactLength,all,fun e => ?_⟩
  simpa only [exactLength] using marginal_of_loss_le A w eligibleY bound e

private theorem foundByMinimalCounts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockSearchByMinimalCounts A w b).1.isSome := by
  obtain ⟨L,found,_⟩ := blockSearchByMinimalCounts_spec A w b
  exact Option.isSome_of_eq_some found

private def blockMinimalCuts {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    List (Finset (Edge n)) × Nat :=
  let result := blockSearchByMinimalCounts A w b
  (result.1.get (foundByMinimalCounts A w b),result.2)

private theorem blockMinimalCuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := (blockMinimalCuts A w b).1
    L.length = T ∧ (∀ X ∈ L, X ∈ blockCandidates A w b) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨L,result,length,localCuts,bound⟩ := blockSearchByMinimalCounts_spec A w b
  have chosen : (blockMinimalCuts A w b).1 = L := Option.get_of_eq_some _ result
  rw [chosen]
  exact ⟨length,fun X member => MinimalInventoryCuts.keep_subset _ (localCuts X member),bound⟩

def cutsByMinimalCounts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let plans := Vector.ofFn (blockMinimalCuts A w)
  (align (T := componentSize A w+1) (certifiedPaid A w) (fun (b : Fin n) => plans[b.val].1)
    (fun b => by simpa only [plans,Vector.getElem_ofFn] using (blockMinimalCuts_spec A w b).1),
    (plans.toList.map Prod.snd).sum)

theorem cutsByMinimalCounts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let T := componentSize A w+1
    let L := (cutsByMinimalCounts A w).1
    L.length = T ∧ (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤ 2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  simpa only [cutsByMinimalCounts,Vector.getElem_ofFn] using
    align_spec A w (Nat.succ_pos _) (fun b => (blockMinimalCuts A w b).1)
      (fun b => (blockMinimalCuts_spec A w b).1) (fun b => (blockMinimalCuts_spec A w b).2.1)
      (fun b => (blockMinimalCuts_spec A w b).2.2)

theorem cutsByMinimalCounts_steps_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    let T := componentSize A w+1
    (cutsByMinimalCounts A w).2 ≤ ∑ b : Fin n, T*CachedInventoryStates.trieRoundBudget
      (coordinates A w b).length ((blockMinimalCandidates A w b).length*T^(coordinates A w b).length) T := by
  simp only [cutsByMinimalCounts,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  exact Finset.sum_le_sum fun b _ =>
    CachedInventoryStates.trieFamilies_steps_le (present (coordinates A w b)) (blockMinimalCandidates A w b) _

private def blockCandidateLists {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    List (List (Edge n)) :=
  (coordinates A w b).sublists.filter fun edges =>
    checkCut (residual A w) (blockDemands A w b) edges.toFinset

private theorem blockCandidateLists_value {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    (blockCandidateLists A w b).map List.toFinset = blockCandidates A w b := by
  simp only [blockCandidateLists,blockCandidates,List.filter_map,Function.comp_def]

def blockMeasuredMinimalCandidates {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    List (Finset (Edge n)) × Nat :=
  let checked := MeasuredMinimalInventoryCuts.keep (blockCandidateLists A w b)
  (checked.1.map List.toFinset,checked.2)

theorem blockMeasuredMinimalCandidates_spec {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let r := (coordinates A w b).length
    let m := (blockCandidates A w b).length
    let result := blockMeasuredMinimalCandidates A w b
    result.1 = blockMinimalCandidates A w b ∧ result.2 ≤ m*(m*(r*(r+1)+2*r+2)+1) := by
  let original := blockCandidateLists A w b
  have distinct : (coordinates A w b).Nodup := (RetainedTapeInput.allPairs_nodup n).filter _
  have fits (X : List (Edge n)) (member : X ∈ original) :
      X.length ≤ (coordinates A w b).length ∧ X.Nodup := by
    have listPart : List.Sublist X (coordinates A w b) := List.mem_sublists.mp (List.mem_filter.mp member).1
    exact ⟨listPart.length_le,distinct.sublist listPart⟩
  obtain ⟨same,charged⟩ := MeasuredMinimalInventoryCuts.keep_spec original fits
  have count : original.length = (blockCandidates A w b).length := by
    rw [← blockCandidateLists_value A w b,List.length_map]
  change (MeasuredMinimalInventoryCuts.keep original).1.map List.toFinset = _ ∧
    (MeasuredMinimalInventoryCuts.keep original).2 ≤ _
  rw [same,show original.map List.toFinset = blockCandidates A w b from blockCandidateLists_value A w b]
  exact ⟨rfl,by simpa only [count] using charged⟩

def blockSearchWithMeasuredPruning {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    Option (List (Finset (Edge n))) × Nat × Nat :=
  let checked := blockMeasuredMinimalCandidates A w b
  let selected := CachedInventoryStates.trieFamilies (present (coordinates A w b)) checked.1
    (componentSize A w+1)
  (selected.1.minOn? (loss A w),checked.2,selected.2)

theorem blockSearchWithMeasuredPruning_value {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    ((blockSearchWithMeasuredPruning A w b).1,(blockSearchWithMeasuredPruning A w b).2.2) =
      blockSearchByMinimalCounts A w b := by
  simp only [blockSearchWithMeasuredPruning,blockSearchByMinimalCounts,(blockMeasuredMinimalCandidates_spec A w b).1]

private def blockCutsWithMeasuredPruning {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    List (Finset (Edge n)) × Nat × Nat :=
  let result := blockSearchWithMeasuredPruning A w b
  let found : result.1.isSome := by
    change (blockSearchWithMeasuredPruning A w b).1.isSome
    rw [congrArg Prod.fst (blockSearchWithMeasuredPruning_value A w b)]
    exact foundByMinimalCounts A w b
  (result.1.get found,result.2)

private theorem blockCutsWithMeasuredPruning_value {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    ((blockCutsWithMeasuredPruning A w b).1,(blockCutsWithMeasuredPruning A w b).2.2) =
      blockMinimalCuts A w b := by
  have matched := blockSearchWithMeasuredPruning_value A w b
  have paid : (blockSearchWithMeasuredPruning A w b).2.2 = (blockSearchByMinimalCounts A w b).2 :=
    congrArg (fun out : Option (List (Finset (Edge n))) × Nat => out.2) matched
  exact Prod.ext (Option.get_congr (congrArg Prod.fst matched)) paid

def cutsWithMeasuredPruning {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat × Nat :=
  let plans := Vector.ofFn (blockCutsWithMeasuredPruning A w)
  let length (b : Fin n) : plans[b.val].1.length = componentSize A w+1 := by
    simp only [plans,Vector.getElem_ofFn]
    change (blockCutsWithMeasuredPruning A w b).1.length = _
    rw [congrArg Prod.fst (blockCutsWithMeasuredPruning_value A w b)]
    exact (blockMinimalCuts_spec A w b).1
  (align (certifiedPaid A w) (fun (b : Fin n) => plans[b.val].1) length,
    (plans.toList.map fun plan => plan.2.1).sum,(plans.toList.map fun plan => plan.2.2).sum)

theorem cutsWithMeasuredPruning_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    ((cutsWithMeasuredPruning A w).1,(cutsWithMeasuredPruning A w).2.2) = cutsByMinimalCounts A w := by
  apply Prod.ext
  · unfold cutsWithMeasuredPruning cutsByMinimalCounts
    apply align_congr
    · funext b
      simp only [Vector.getElem_ofFn]
      exact congrArg Prod.fst (blockCutsWithMeasuredPruning_value A w b)
    · intro b
      simp only [Vector.getElem_ofFn]
      change (blockCutsWithMeasuredPruning A w b).1.length = _
      rw [congrArg Prod.fst (blockCutsWithMeasuredPruning_value A w b)]
      exact (blockMinimalCuts_spec A w b).1
    · intro b
      simp only [Vector.getElem_ofFn]
      exact (blockMinimalCuts_spec A w b).1
  · have same (b : Fin n) := congrArg Prod.snd (blockCutsWithMeasuredPruning_value A w b)
    simp only [cutsWithMeasuredPruning,cutsByMinimalCounts,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn]
    exact Finset.sum_congr rfl fun b _ => same b

theorem cutsWithMeasuredPruning_pruning_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cutsWithMeasuredPruning A w).2.1 ≤ ∑ b : Fin n,
      let r := (coordinates A w b).length
      let m := (blockCandidates A w b).length
      m*(m*(r*(r+1)+2*r+2)+1) := by
  simp only [cutsWithMeasuredPruning,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  exact Finset.sum_le_sum fun b _ => (blockMeasuredMinimalCandidates_spec A w b).2

theorem blockMinimalCandidates_sperner {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    let r := (blockArcs A w b).card
    (blockMinimalCandidates A w b).length ≤ r.choose (r/2) := by
  have distinct : (coordinates A w b).Nodup := (RetainedTapeInput.allPairs_nodup n).filter _
  have mapped : ((coordinates A w b).sublists.map List.toFinset).Nodup := by
    apply distinct.sublists.map_on
    intro L left R right same
    exact MinimalInventoryAntichain.sublist_toFinset_injective distinct
      (List.mem_sublists.mp left) (List.mem_sublists.mp right) same
  have choicesDistinct : (blockCandidates A w b).Nodup := mapped.filter _
  have inside (Y : Finset (Edge n)) (member : Y ∈ blockCandidates A w b) : Y ⊆ blockArcs A w b :=
    ((mem_blockCandidates A w b Y).mp member).1
  exact MinimalInventoryAntichain.minimal_distinct_bound _ _ inside choicesDistinct

theorem cutsWithMeasuredPruning_key_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    let T := componentSize A w+1
    (cutsWithMeasuredPruning A w).2.2 ≤ ∑ b : Fin n,
      let k := (coordinates A w b).length
      let r := (blockArcs A w b).card
      T*CachedInventoryStates.trieRoundBudget k (r.choose (r/2)*T^k) T := by
  let T := componentSize A w+1
  have old : (cutsWithMeasuredPruning A w).2.2 = (cutsByMinimalCounts A w).2 :=
    congrArg Prod.snd (cutsWithMeasuredPruning_value A w)
  rw [old]
  refine (cutsByMinimalCounts_steps_le A w).trans (Finset.sum_le_sum fun b _ => ?_)
  unfold CachedInventoryStates.trieRoundBudget
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (blockMinimalCandidates_sperner A w b)))

end DirectedFlowCutGap.RationalDisjointResidualInventories
