import DirectedFlowCutGap.UsedSurplusLabels

/-! Labels with no outgoing arc have empty cut blocks even if they own
isolated vertices. Enumerate only labels reached at actual arc tails. -/
namespace DirectedFlowCutGap.UsedArcBlocks

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open LabelledSurplusDraw (block)
open RefinedSurplusBlocks (restrict localCuts)
open UniformShortBlocks (atPadded atPadded_get)

def ordered {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) : List (Fin k) :=
  (((RetainedTapeInput.allPairs n).filter fun e => A[e.1.val][e.2.val]).map fun e => label e.1).dedup

def active {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) : Finset (Fin k) :=
  (ordered A label).toFinset

theorem ordered_mem {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) (i : Fin k) :
    i ∈ ordered A label ↔ i ∈ active A label := by simp [active]

theorem reached_iff {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) (i : Fin k) :
    i ∈ active A label ↔ (block A label i).Nonempty := by
  rw [← ordered_mem]
  unfold ordered
  simp only [List.mem_dedup, List.mem_map, List.mem_filter, RetainedTapeInput.mem_allPairs,
    true_and, Finset.Nonempty, block, Finset.mem_filter]
  constructor
  · rintro ⟨e, present, rfl⟩
    exact ⟨e, (arcSet_value A).symm ▸ (mem_graphEdges (graph A) e).mpr present, rfl⟩
  · rintro ⟨e,present,heq⟩
    exact ⟨e, (mem_graphEdges (graph A) e).mp ((arcSet_value A) ▸ present), heq⟩

theorem ordered_length {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) :
    (ordered A label).length ≤ n := by
  have nodup : (ordered A label).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup nodup]
  apply (Finset.card_le_card (t := UsedSurplusLabels.active label) ?_).trans
    (UsedSurplusLabels.active_card label)
  intro i found
  obtain ⟨e,h⟩ := (reached_iff A label i).mp found
  exact Finset.mem_image.mpr ⟨e.1,Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩

theorem ordered_length_labels {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) :
    (ordered A label).length ≤ k := by
  have nodup : (ordered A label).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup nodup]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Finset.card_le_card (Finset.subset_univ (ordered A label).toFinset))

theorem absent_block {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k)
    (i : Fin k) (absent : i ∉ active A label) : block A label i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e inside
  exact absent ((reached_iff A label i).mpr ⟨e,inside⟩)

theorem empty_total {n : Nat} (A : Adjacency n) (w : Weights n) :
    originalTotal (restrict A ∅) w = 0 := by
  unfold originalTotal
  apply Finset.sum_eq_zero
  rintro ⟨u,v⟩ _
  simp [originalWeight, restrict]

private theorem absent_cut {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (i : Fin k) (absent : i ∉ active A label) (t : Fin (2*n)) :
    atPadded (localCuts A w (block A label i)) t = ∅ := by
  rw [absent_block A label i absent]
  unfold localCuts
  simp only [empty_total A w, zero_lt_one, ite_true]
  rw [atPadded_get _ t (by simp)]
  exact List.mem_singleton.mp (UniformFamilyPad.repeatTo_member (List.get_mem _ _))

theorem build_eq {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) (i : Fin (2*n)) :
    (active A label).biUnion (fun j => atPadded (localCuts A w (block A label j)) i) =
      LabelledSurplusDraw.build A w label i := by
  unfold LabelledSurplusDraw.build RefinedSurplusBlocks.build UniformShortBlocks.shortFamily
    UniformShortBlocks.alignedFamily
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, _, inside⟩
    exact ⟨j,inside⟩
  · rintro ⟨j,inside⟩
    by_cases occurs : j ∈ active A label
    · exact ⟨j,occurs,inside⟩
    · rw [absent_cut A w label j occurs i] at inside
      exact (Finset.notMem_empty e inside).elim

end DirectedFlowCutGap.UsedArcBlocks
