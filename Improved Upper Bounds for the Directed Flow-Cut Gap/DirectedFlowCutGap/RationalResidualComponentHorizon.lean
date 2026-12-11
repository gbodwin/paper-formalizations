import DirectedFlowCutGap.ShortUniformResidualBlocks
import DirectedFlowCutGap.RationalCertifiedResidualUniform
import DirectedFlowCutGap.AutomaticWeakLabels

/-! Compute a safe bound from the largest component of the certified
residual graph. Original demands and the original factor are retained. -/
namespace DirectedFlowCutGap.RationalResidualComponentHorizon

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalShortUniformSearch (eligible eligible_value searchInventoryWithin)
open RationalCertifiedResidualUniform (inventoryCuts inventoryCuts_length_le searchInventoryWithin_of_original_witness)
open RationalCertifiedResidualUniform (certifiedPaid certifiedPaid_subset residualBound residualArcs_subset_bound)
open ShortUniformResidualMarginal (paidArcs residualArcs)
open ShortUniformResidualBlocks (edge_uniform_at_original_residual_component_count countP_ofFn_eq_card)
open HeavyResidualSurplusQuota (remove)
open ExactFlowCutGap (efg)

def labels {n : Nat} (A : Adjacency n) (w : Weights n) : Vector (Fin n) n :=
  (AutomaticWeakLabels.derive (remove A (certifiedPaid A w))).1

def componentSize {n : Nat} (A : Adjacency n) (w : Weights n) : Nat :=
  let classes := labels A w
  let pending := residualBound A w
  Finset.univ.sup fun b : Fin n => (pending.filter fun e => classes[e.1.val] = b).card

theorem componentSize_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    componentSize A w ≤ (residualBound A w).card := by
  apply Finset.sup_le
  intro b _
  exact Finset.card_filter_le _ _

theorem labels_stay {n : Nat} (A : Adjacency n) (w : Weights n) {s t : Fin n}
    (edge : (graph A).Adj s t) (unpaid : (s,t) ∉ paidArcs (graph A) (weights w)) :
    (labels A w)[s.val] = (labels A w)[t.val] := by
  apply AutomaticWeakLabels.adjacent
  have remains : (s,t) ∉ certifiedPaid A w := fun removed => unpaid (certifiedPaid_subset A w removed)
  change A[s.val][t.val] = true at edge
  change (remove A (certifiedPaid A w))[s.val][t.val] = true
  simp [remove,edge,remains]

theorem residualComponent_card_le {n : Nat} (A : Adjacency n) (w : Weights n) (b : Fin n) :
    ((residualArcs (graph A) (weights w)).filter fun e => (labels A w)[e.1.val] = b).card ≤
      componentSize A w := by
  have within : (residualArcs (graph A) (weights w)).filter (fun e => (labels A w)[e.1.val] = b) ⊆
      (residualBound A w).filter (fun e => (labels A w)[e.1.val] = b) := by
    intro e found
    obtain ⟨original,owner⟩ := Finset.mem_filter.mp found
    exact Finset.mem_filter.mpr ⟨residualArcs_subset_bound A w original,owner⟩
  apply (Finset.card_le_card within).trans
  exact Finset.le_sup (f := fun j : Fin n =>
    ((residualBound A w).filter fun e => (labels A w)[e.1.val] = j).card) (Finset.mem_univ b)

def familyCount {n : Nat} (A : Adjacency n) (w : Weights n) : Nat :=
  RationalShortUniformSearch.inventoryFamilyCount (inventoryCuts A w) (componentSize A w+1)

theorem familyCount_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    let r := (residualBound A w).card
    let c := componentSize A w
    familyCount A w ≤ (c+1)*(2^r)^(c+1) :=
  RationalShortUniformSearch.inventoryFamilyCount_le (inventoryCuts_length_le A w) (by positivity) _

def search {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  searchInventoryWithin A w (inventoryCuts A w) (componentSize A w+1)

theorem witness_of_componentSize {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    ∃ L : List (Finset (Edge n)), L.length = componentSize A w+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(weights w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  obtain ⟨F,valid,law⟩ := edge_uniform_at_original_residual_component_count (graph A) (weights w)
    (fun s => (labels A w)[s.val]) (fun {s t} edge unpaid => labels_stay A w (s := s) (t := t) edge unpaid)
    (residualComponent_card_le A w)
  let witness := List.ofFn F
  have length : witness.length = componentSize A w+1 := List.length_ofFn
  have good (X : Finset (Edge n)) (member : X ∈ witness) : Good A w X ∧ X ⊆ eligible A w := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    obtain ⟨_,_,allowed,cut⟩ := valid i
    exact ⟨⟨allowed.trans (Finset.filter_subset _ _),fun s t requested => cut s t ((demands_iff A w _).mp requested)⟩,
      (eligible_value A w).symm ▸ allowed⟩
  have score (e : Edge n) :
      (witness.countP (fun X => decide (e ∈ X)) : ℝ)/(witness.length : ℝ) ≤
        2*(α : ℝ)*(weights w e : ℝ) := by
    rw [length,countP_ofFn_eq_card F (fun X => e ∈ X)]
    exact law e
  exact ⟨witness,length,good,score⟩

theorem search_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    ∃ L, search A w = some L ∧ 0 < L.length ∧ L.length ≤ componentSize A w+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨witness,length,good,score⟩ := witness_of_componentSize A w
  exact searchInventoryWithin_of_original_witness A w witness (by rw [length]; positivity) length.le good score

end DirectedFlowCutGap.RationalResidualComponentHorizon
