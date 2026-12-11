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

private theorem paid_subset {n : Nat} (A : Adjacency n) (w : Weights n) :
    certifiedPaid A w ⊆ paidArcs (graph A) (weights w) := by
  intro e member
  obtain ⟨eligibleEdge,unconstrained⟩ := Finset.mem_sdiff.mp member
  exact Finset.mem_sdiff.mpr ⟨eligible_value A w ▸ eligibleEdge,fun constrained =>
    unconstrained (constraints_cover A w constrained)⟩

private theorem surviving_edge {n : Nat} (A : Adjacency n) (w : Weights n)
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
  exact surviving_edge A w ((demands_iff A w (s,t)).mpr requested) path
    (fun _ on member => Finset.disjoint_left.mp avoids on (paid_subset A w member)) onPath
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
      have counted := surviving_edge A w requested path avoids onPath unpaid
      rw [empty] at counted
      exact Finset.notMem_empty e counted
    refine ⟨[certifiedPaid A w],search_empty_residual A w empty,by simp,by simp [empty],?_,?_⟩
    · intro Y member
      rw [List.mem_singleton.mp member]
      exact ⟨paidCut,paidEligible⟩
    · intro e
      by_cases inside : e ∈ certifiedPaid A w
      · obtain ⟨inS,notConstrained⟩ := Finset.mem_sdiff.mp (paid_subset A w inside)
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

end DirectedFlowCutGap.RationalCertifiedResidualUniform
