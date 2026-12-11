import DirectedFlowCutGap.ShortUniformResidualMarginal
import DirectedFlowCutGap.RationalCertifiedShortUniformSearch
import DirectedFlowCutGap.RationalDemandPathCorridor
import DirectedFlowCutGap.HeavyResidualSurplusQuota

/-! A certified residual walk corridor bounds the family horizon without
computing the exact universal factor. -/
namespace DirectedFlowCutGap.RationalCertifiedResidualUniform

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands demands_iff)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open RationalShortUniformSearch (eligible eligible_value searchWithin searchWithin_of_witness)
open RationalCertifiedShortUniformSearch (constraints constraints_cover)
open RationalDemandPathCorridor (corridor corridor_covers)
open ShortUniformResidualMarginal (paidArcs residualArcs mem_residualArcs edge_uniform_at_original_residual_arc_count)
open ShortUniformMarginal (positiveNonloopArcs)
open HeavyResidualSurplusQuota (remove)
open ExactFlowCutGap (efg)

def certifiedPaid {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  eligible A w \ constraints A w

def residualBound {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  let pending := constraints A w
  if pending = ∅ then ∅ else pending ∩ corridor (remove A (certifiedPaid A w)) (demands A w)

theorem residualBound_subset {n : Nat} (A : Adjacency n) (w : Weights n) :
    residualBound A w ⊆ constraints A w := by
  dsimp only [residualBound]
  split
  · exact Finset.empty_subset _
  · exact Finset.inter_subset_left

theorem certifiedPaid_subset {n : Nat} (A : Adjacency n) (w : Weights n) :
    certifiedPaid A w ⊆ paidArcs (graph A) (weights w) := by
  intro e member
  obtain ⟨eligibleEdge,unconstrained⟩ := Finset.mem_sdiff.mp member
  exact Finset.mem_sdiff.mpr ⟨eligible_value A w ▸ eligibleEdge,fun constrained =>
    unconstrained (constraints_cover A w constrained)⟩

theorem edge_mem_residualBound_of_path {n : Nat} (A : Adjacency n) (w : Weights n)
    {s t : Fin n} (requested : (s,t) ∈ demands A w) (path : SimplePath (graph A) s t)
    (avoids : path.EdgeAvoids (certifiedPaid A w)) {e : Edge n} (onPath : e ∈ path.edges)
    (unpaid : e ∈ constraints A w) : e ∈ residualBound A w := by
  let retained : SimplePath (graph (remove A (certifiedPaid A w))) s t :=
    path.changeGraph fun i => by
      have arc := path.adjacent i
      have notPaid := avoids _ (path.edgeAt_mem_edges i)
      change A[(path.vertex i.castSucc).val][(path.vertex i.succ).val] = true at arc
      change (path.vertex i.castSucc,path.vertex i.succ) ∉ certifiedPaid A w at notPaid
      change (remove A (certifiedPaid A w))[(path.vertex i.castSucc).val][(path.vertex i.succ).val] = true
      simp [remove,arc,notPaid]
  have onRetained : e ∈ retained.edges := by simpa only [retained,SimplePath.changeGraph_edges] using onPath
  have pending : constraints A w ≠ ∅ := fun empty => Finset.notMem_empty e (empty ▸ unpaid)
  rw [residualBound,ite_eq_right pending]
  exact Finset.mem_inter.mpr ⟨unpaid,corridor_covers _ _ requested retained onRetained⟩

theorem residualArcs_subset_bound {n : Nat} (A : Adjacency n) (w : Weights n) :
    residualArcs (graph A) (weights w) ⊆ residualBound A w := by
  intro e present
  obtain ⟨unpaid,s,t,path,requested,avoids,onPath⟩ := mem_residualArcs.mp present
  exact edge_mem_residualBound_of_path A w ((demands_iff A w (s,t)).mpr requested) path
    (fun _ on member => Finset.disjoint_left.mp avoids on (certifiedPaid_subset A w member)) onPath
    (constraints_cover A w unpaid)

def search {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  let pending := residualBound A w
  if pending = ∅ then some [certifiedPaid A w] else searchWithin A w (pending.card+1)

theorem search_empty_residual {n : Nat} (A : Adjacency n) (w : Weights n)
    (empty : residualBound A w = ∅) : search A w = some [certifiedPaid A w] := by
  simp only [search,ite_eq_left empty]

theorem search_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    ∃ L, search A w = some L ∧ 0 < L.length ∧ L.length ≤ (residualBound A w).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  obtain ⟨R,positive,short,valid,law⟩ := edge_uniform_at_original_residual_arc_count (graph A) (weights w)
  have bound := short.trans (Nat.add_le_add_right (Finset.card_le_card (residualArcs_subset_bound A w)) 1)
  have eligibleActual : eligible A w ⊆ graphEdges (graph A) := by
    rw [eligible_value]
    exact Finset.filter_subset _ _
  have good (X : Finset (Edge n)) (member : X ∈ R) : Good A w X ∧ X ⊆ eligible A w := by
    obtain ⟨_,_,allowed,meets⟩ := valid X member
    have usable : X ⊆ eligible A w := (eligible_value A w).symm ▸ allowed
    exact ⟨⟨usable.trans eligibleActual,fun s t requested => meets s t ((demands_iff A w (s,t)).mp requested)⟩,usable⟩
  by_cases empty : residualBound A w = ∅
  · have paidEligible : certifiedPaid A w ⊆ eligible A w := Finset.sdiff_subset
    obtain ⟨X,inR⟩ := List.length_pos_iff_exists_mem.mp positive
    obtain ⟨cuts,allowed⟩ := good X inR
    have paidCut : Good A w (certifiedPaid A w) := by
      refine ⟨paidEligible.trans eligibleActual,?_⟩
      intro s t requested
      by_contra! fails
      obtain ⟨path,avoids⟩ := (not_edgeCutsPair_iff _ _ _ _).mp fails
      obtain ⟨e,onPath,selected⟩ := cuts.2 s t requested path
      have unpaid : e ∈ constraints A w := by
        by_contra absent
        exact avoids e onPath (Finset.mem_sdiff.mpr ⟨allowed selected,absent⟩)
      have counted := edge_mem_residualBound_of_path A w requested path avoids onPath unpaid
      rw [empty] at counted
      exact Finset.notMem_empty e counted
    refine ⟨[certifiedPaid A w],search_empty_residual A w empty,by simp,by simp [empty],?_,?_⟩
    · intro Y member
      rw [List.mem_singleton.mp member]
      exact ⟨paidCut,paidEligible⟩
    · intro e
      by_cases inside : e ∈ certifiedPaid A w
      · obtain ⟨inS,notConstrained⟩ := Finset.mem_sdiff.mp (certifiedPaid_subset A w inside)
        have paid : 1 ≤ 2*(α : ℝ)*(weights w e : ℝ) := le_of_not_gt fun low =>
          notConstrained (Finset.mem_filter.mpr ⟨inS,low⟩)
        have weight := (originalWeight_eq A w e).trans
          (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp (eligibleActual (paidEligible inside))))
        have same : (originalWeight A w e : ℝ) = (weights w e : ℝ) :=
          congrArg (fun q : ℝ≥0 => (q : ℝ)) weight
        simp only [List.countP_singleton,decide_eq_true inside,ite_true,List.length_cons,List.length_nil,
          Nat.zero_add,Nat.cast_one,div_one,same]
        exact paid
      · simp only [List.countP_singleton,decide_eq_false inside,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_div]
        positivity
  · obtain ⟨L,found,rest⟩ := searchWithin_of_witness (a := α) A w R positive bound good (fun e _ => law e)
    exact ⟨L,by simpa only [search,ite_eq_right empty] using found,rest⟩

private def coordinates {n : Nat} (A : Adjacency n) (w : Weights n) : List (Edge n) :=
  let pending := residualBound A w
  (RetainedTapeInput.allPairs n).filter fun e => decide (e ∈ pending)

private theorem coordinates_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (coordinates A w).toFinset = residualBound A w := by
  ext e
  simp [coordinates,RetainedTapeInput.mem_allPairs]

def inventoryCuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let paid := certifiedPaid A w
  let original := demands A w
  ((coordinates A w).sublists.map fun arcs => paid ∪ arcs.toFinset).filter
    (RationalExactEdgeOracle.checkDemandCut A original)

theorem inventoryCuts_length_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    (inventoryCuts A w).length ≤ 2^(residualBound A w).card := by
  have distinct : (coordinates A w).Nodup := (RetainedTapeInput.allPairs_nodup n).filter _
  have count : (coordinates A w).length = (residualBound A w).card :=
    (List.toFinset_card_of_nodup distinct).symm.trans (congrArg Finset.card (coordinates_value A w))
  unfold inventoryCuts
  refine (List.length_filter_le _ _).trans_eq ?_
  rw [List.length_map,List.length_sublists,count]

theorem mem_inventoryCuts {n : Nat} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n)) :
    X ∈ inventoryCuts A w ↔ Good A w X ∧ certifiedPaid A w ⊆ X ∧
      X ⊆ certifiedPaid A w ∪ residualBound A w := by
  let P := certifiedPaid A w
  let pending := residualBound A w
  simp only [inventoryCuts,List.mem_filter,RationalExactEdgeOracle.checkDemandCut_original_iff]
  constructor
  · rintro ⟨listed,valid⟩
    obtain ⟨arcs,sub,rfl⟩ := List.mem_map.mp listed
    have fixed : arcs.toFinset ⊆ pending := by
      change arcs.toFinset ⊆ residualBound A w
      rw [← coordinates_value A w]
      intro e member
      exact List.mem_toFinset.mpr ((List.mem_sublists.mp sub).subset (List.mem_toFinset.mp member))
    exact ⟨valid,Finset.subset_union_left,Finset.union_subset_union (Finset.Subset.refl P) fixed⟩
  · rintro ⟨valid,includes,within⟩
    let arcs := (coordinates A w).filter fun e => decide (e ∈ X)
    have same : P ∪ arcs.toFinset = X := by
      ext e
      have onList : e ∈ coordinates A w ↔ e ∈ pending := by
        change e ∈ coordinates A w ↔ e ∈ residualBound A w
        rw [← coordinates_value A w,List.mem_toFinset]
      simp only [Finset.mem_union,arcs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,onList]
      exact ⟨fun hit => hit.elim (fun fixed => includes fixed) And.right,fun found => by
        rcases Finset.mem_union.mp (within found) with paid | stays
        · exact Or.inl paid
        · exact Or.inr ⟨stays,found⟩⟩
    exact ⟨List.mem_map.mpr ⟨arcs,List.mem_sublists.mpr List.filter_sublist,same⟩,valid⟩

private theorem paid_eligible {n : Nat} (A : Adjacency n) (w : Weights n) :
    certifiedPaid A w ⊆ eligible A w := Finset.sdiff_subset

private theorem pending_eligible {n : Nat} (A : Adjacency n) (w : Weights n) :
    residualBound A w ⊆ eligible A w := (residualBound_subset A w).trans (Finset.filter_subset _ _)

private theorem trim_valid {n : Nat} (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (good : Good A w X) (allowed : X ⊆ eligible A w) :
    Good A w (certifiedPaid A w ∪ (X ∩ residualBound A w)) := by
  have actual : eligible A w ⊆ graphEdges (graph A) := by
    rw [eligible_value]
    exact Finset.filter_subset _ _
  refine ⟨Finset.union_subset ((paid_eligible A w).trans actual)
    (Finset.inter_subset_left.trans (allowed.trans actual)),?_⟩
  intro s t requested path
  by_cases hit : ∃ e ∈ path.edges, e ∈ certifiedPaid A w
  · obtain ⟨e,there,paid⟩ := hit
    exact ⟨e,there,Finset.mem_union_left _ paid⟩
  · obtain ⟨e,onPath,selected⟩ := good.2 s t requested path
    have avoids : path.EdgeAvoids (certifiedPaid A w) := fun e there paid => hit ⟨e,there,paid⟩
    have unpaid : e ∈ constraints A w := by
      by_contra absent
      exact avoids e onPath (Finset.mem_sdiff.mpr ⟨allowed selected,absent⟩)
    have inBound := edge_mem_residualBound_of_path A w requested path avoids onPath unpaid
    exact ⟨e,onPath,Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨selected,inBound⟩)⟩

def inventoryFamilyCount {n : Nat} (A : Adjacency n) (w : Weights n) : Nat :=
  RationalShortUniformSearch.inventoryFamilyCount (inventoryCuts A w) ((residualBound A w).card+1)

theorem inventoryFamilyCount_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    let r := (residualBound A w).card
    inventoryFamilyCount A w ≤ (r+1)*(2^r)^(r+1) :=
  RationalShortUniformSearch.inventoryFamilyCount_le (inventoryCuts_length_le A w) (by positivity) _

/-- Minimize the original rational objective among short families generated
from subsets of the residual coordinates and the fixed paid cut. -/
def inventorySearch {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  let pending := residualBound A w
  if pending = ∅ then some [certifiedPaid A w] else
    RationalShortUniformSearch.searchInventoryWithin A w (inventoryCuts A w) (pending.card+1)

theorem inventorySearch_empty_residual {n : Nat} (A : Adjacency n) (w : Weights n)
    (empty : residualBound A w = ∅) : inventorySearch A w = some [certifiedPaid A w] := by
  simp only [inventorySearch,ite_eq_left empty]

theorem searchInventoryWithin_of_original_witness {n cap : Nat} (A : Adjacency n) (w : Weights n)
    (R : List (Finset (Edge n))) (positive : 0 < R.length) (bound : R.length ≤ cap)
    (validOriginal : ∀ X ∈ R, Good A w X ∧ X ⊆ eligible A w)
    (law : ∀ e, (R.countP (fun X => decide (e ∈ X)) : ℝ)/(R.length : ℝ) ≤
      2*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(weights w e : ℝ)) :
    ∃ L, RationalShortUniformSearch.searchInventoryWithin A w (inventoryCuts A w) cap = some L ∧
      0 < L.length ∧ L.length ≤ cap ∧ (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  let P := certifiedPaid A w
  let pending := residualBound A w
  let trim (X : Finset (Edge n)) := P ∪ (X ∩ pending)
  have allChoices (X : Finset (Edge n)) (member : X ∈ inventoryCuts A w) : Good A w X ∧ X ⊆ eligible A w := by
    obtain ⟨cut,_,range⟩ := (mem_inventoryCuts A w X).mp member
    exact ⟨cut,range.trans (Finset.union_subset (paid_eligible A w) (pending_eligible A w))⟩
  have witness (Y : Finset (Edge n)) (member : Y ∈ R.map trim) : Y ∈ inventoryCuts A w := by
    obtain ⟨X,inR,rfl⟩ := List.mem_map.mp member
    obtain ⟨original,allowed⟩ := validOriginal X inR
    exact (mem_inventoryCuts A w _).mpr ⟨trim_valid A w original allowed,Finset.subset_union_left,
      Finset.union_subset_union (Finset.Subset.refl P) Finset.inter_subset_right⟩
  have trimmedMarginals (e : Edge n) (_ : e ∈ eligible A w) :
      ((R.map trim).countP (fun X => decide (e ∈ X)) : ℝ)/((R.map trim).length : ℝ) ≤
        2*(α : ℝ)*(weights w e : ℝ) := by
    rw [List.length_map]
    by_cases paid : e ∈ P
    · obtain ⟨inS,notConstrained⟩ := Finset.mem_sdiff.mp (certifiedPaid_subset A w paid)
      have allowance : 1 ≤ 2*(α : ℝ)*(weights w e : ℝ) := le_of_not_gt fun low =>
        notConstrained (Finset.mem_filter.mpr ⟨inS,low⟩)
      have numerator : ((R.map trim).countP (fun X => decide (e ∈ X)) : ℝ) ≤ (R.length : ℝ) := by
        exact_mod_cast (List.countP_le_length (l := R.map trim)).trans_eq (List.length_map ..)
      exact ((div_le_iff₀ (Nat.cast_pos.mpr positive)).mpr (by simpa only [one_mul] using numerator)).trans allowance
    · have fewer : (R.map trim).countP (fun X => decide (e ∈ X)) ≤ R.countP (fun X => decide (e ∈ X)) := by
        rw [List.countP_map]
        apply List.countP_mono_left
        intro X _ selected
        exact decide_eq_true ((Finset.mem_inter.mp ((Finset.mem_union.mp (of_decide_eq_true selected)).resolve_left paid)).1)
      exact (div_le_div_of_nonneg_right (by exact_mod_cast fewer) (by positivity)).trans (law e)
  have trimmedPositive : 0 < (R.map trim).length := by simpa only [List.length_map] using positive
  have trimmedBound : (R.map trim).length ≤ cap := by simpa only [List.length_map] using bound
  exact RationalShortUniformSearch.searchInventoryWithin_of_witness (a := α)
    A w (inventoryCuts A w) (R.map trim) trimmedPositive trimmedBound allChoices witness trimmedMarginals

theorem inventorySearch_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    ∃ L, inventorySearch A w = some L ∧ 0 < L.length ∧ L.length ≤ (residualBound A w).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  by_cases empty : residualBound A w = ∅
  · obtain ⟨L,found,rest⟩ := search_spec A w
    rw [search_empty_residual A w empty] at found
    cases Option.some.inj found
    exact ⟨_,inventorySearch_empty_residual A w empty,rest⟩
  obtain ⟨R,positive,short,valid,law⟩ := edge_uniform_at_original_residual_arc_count (graph A) (weights w)
  have bound := short.trans (Nat.add_le_add_right (Finset.card_le_card (residualArcs_subset_bound A w)) 1)
  have validOriginal (X : Finset (Edge n)) (member : X ∈ R) : Good A w X ∧ X ⊆ eligible A w := by
    obtain ⟨_,_,inside,cut⟩ := valid X member
    have actual : X ⊆ graphEdges (graph A) := inside.trans (Finset.filter_subset _ _)
    exact ⟨⟨actual,fun s t far => cut s t ((demands_iff A w _).mp far)⟩,(eligible_value A w).symm ▸ inside⟩
  obtain ⟨L,found,rest⟩ := searchInventoryWithin_of_original_witness A w R positive bound validOriginal law
  exact ⟨L,by simpa only [inventorySearch,ite_eq_right empty] using found,rest⟩

end DirectedFlowCutGap.RationalCertifiedResidualUniform
