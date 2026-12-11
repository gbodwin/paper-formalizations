import OnlineReachabilityPreservers.LongRowLayerSupport

/-! Count and use the mergers available from singleton-only copies. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- The set of layers using a label, including its singleton incidences. -/
def occupiedLabelLayers {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [DecidableEq V] (paths : C → I → List V) (v : V) : Finset C :=
  univ.filter (fun c => 0 < (occurrences (fun i => (paths c i).toFinset) v).card)

/-- The layers using a label in at least one row of length at least two. -/
def nontrivialLabelLayers {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [DecidableEq V] (paths : C → I → List V) (v : V) : Finset C :=
  univ.filter (fun c => 0 < ((occurrences (fun i => (paths c i).toFinset) v).filter
    (fun i => 2 ≤ (paths c i).length)).card)

private theorem nontrivialLabelLayers_subset {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [DecidableEq V] (paths : C → I → List V) (v : V) :
    nontrivialLabelLayers paths v ⊆ occupiedLabelLayers paths v := by
  intro c member
  simp only [nontrivialLabelLayers, occupiedLabelLayers, mem_filter, mem_univ, true_and] at member ⊢
  exact member.trans_le (card_le_card (filter_subset _ _))

private theorem mem_nontrivialLabelLayers_of_row {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [DecidableEq V] (paths : C → I → List V)
    {c : C} {i : I} {v : V} (long : 2 ≤ (paths c i).length) (on : v ∈ paths c i) :
    c ∈ nontrivialLabelLayers paths v := by
  refine mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨i, mem_filter.mpr ⟨?_, long⟩⟩⟩
  exact mem_occurrences.mpr (List.mem_toFinset.mpr on)

/-- Keep forest choices on copies in long rows, and choose every
occupied copy used only in singleton rows. -/
def singletonOnlyMergeChoices {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [DecidableEq V] [DecidableEq C]
    (paths : C → I → List V) (guard : V → Finset C) (v : V) : Finset C :=
  (guard v ∩ nontrivialLabelLayers paths v) ∪ (occupiedLabelLayers paths v \ nontrivialLabelLayers paths v)

/-- Merge the chosen long-row copies together with every singleton-only
copy of the same label. Only the long-row choices need a forest
certificate, and the full output keeps all rows in both bridge modes. -/
theorem singletonOnlyMergeChoices_admissible {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (guard : V → Finset C) (simple : ∀ c i, (paths c i).Nodup)
    {k : ℕ} {half : Bool} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (forest : (pathIncidenceGraph (chosenLayerSupports guard)).IsAcyclic) :
    localOrderAdmissible half k (coalescedListFamilies paths (forestMergeTags (singletonOnlyMergeChoices paths guard))) := by
  refine forestMergedListFamilies_admissible_of_long_row_forest paths
    (singletonOnlyMergeChoices paths guard) guard simple allowed ?_ forest
  intro c i v long on chosen
  rcases mem_union.mp chosen with selected | singleton
  · exact (mem_inter.mp selected).1
  · exact ((mem_sdiff.mp singleton).2 (mem_nontrivialLabelLayers_of_row paths long on)).elim

private theorem singletonOnlyMergeChoices_subset {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [DecidableEq V] [DecidableEq C]
    (paths : C → I → List V) (guard : V → Finset C) (v : V) :
    singletonOnlyMergeChoices paths guard v ⊆ occupiedLabelLayers paths v :=
  union_subset (inter_subset_right.trans (nontrivialLabelLayers_subset paths v)) sdiff_subset

/-- The exact number of occupied copies after the merger includes the
savings from both the forest-selected long-row copies and the
singleton-only copies. The merger removes one fewer than the total
chosen count when that count is positive. -/
theorem singletonOnlyMergeChoices_activeVertices_card {I V C : Type*}
    [Fintype I] [Fintype V] [Fintype C] [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (guard : V → Finset C) :
    (activeListVertices (coalescedListFamilies paths (forestMergeTags (singletonOnlyMergeChoices paths guard)))).card =
      ∑ v, ((occupiedLabelLayers paths v).card -
        (((guard v ∩ nontrivialLabelLayers paths v).card +
          (occupiedLabelLayers paths v \ nontrivialLabelLayers paths v).card) - 1)) := by
  rw [forestMergedListFamilies_activeVertices_card]
  change (∑ v, ((occupiedLabelLayers paths v).card -
      (((occupiedLabelLayers paths v) ∩ singletonOnlyMergeChoices paths guard v).card - 1))) = _
  apply sum_congr rfl
  intro v _
  rw [inter_eq_right.mpr (singletonOnlyMergeChoices_subset paths guard v)]
  have disjoint : Disjoint (guard v ∩ nontrivialLabelLayers paths v)
      (occupiedLabelLayers paths v \ nontrivialLabelLayers paths v) :=
    Finset.disjoint_left.mpr fun _ on excluded => (mem_sdiff.mp excluded).2 (mem_inter.mp on).2
  rw [singletonOnlyMergeChoices, card_union_of_disjoint disjoint]


/-- Fit the merged copies to both original budgets after checking their
exact occupied counts, the ordinary and merged degree caps, and the
mass available to the rectangle extraction and peeling. -/
theorem frozen_of_singleton_only_layer_mergers_with_room
    {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (guard : V → Finset C) (simple : ∀ c i, (paths c i).Nodup)
    {half : Bool} {k n p M retention : ℕ} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (forest : (pathIncidenceGraph (chosenLayerSupports guard)).IsAcyclic)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertexFit : 3 * (∑ v, ((occupiedLabelLayers paths v).card -
      (((guard v ∩ nontrivialLabelLayers paths v).card +
        (occupiedLabelLayers paths v \ nontrivialLabelLayers paths v).card) - 1))) ≤ 4 * n)
    (rowFit : 3 * (∑ c, (activeListIndices (paths c)).card) ≤ 4 * p)
    (lengthCap : ∀ c i, (paths c i).length ≤ 4 * M / p)
    (degreeCap : ∀ v c, (occurrences (fun i => (paths c i).toFinset) v).card ≤ 4 * M / n)
    (mergedCap : ∀ v, (∑ c ∈ singletonOnlyMergeChoices paths guard v,
      (occurrences (fun i => (paths c i).toFinset) v).card) ≤ 4 * M / n)
    (massCap : (∑ c, ∑ i, (paths c i).length) ≤ M)
    (massFloor : 8 * (retention + 2) * M ≤ 9 * retention * (∑ c, ∑ i, (paths c i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let chosen := singletonOnlyMergeChoices paths guard
  have admissible := singletonOnlyMergeChoices_admissible paths guard simple allowed forest
  refine frozen_of_admissible_coalesced_layers_with_room paths (forestMergeTags chosen) simple admissible
    hn hp dense long ?_ rowFit lengthCap ?_ massCap massFloor
  · rw [← coalescedListFamilies_activeVertices_card,
      singletonOnlyMergeChoices_activeVertices_card]
    exact vertexFit
  · intro v tag
    exact forestMergeTags_degree_cap chosen v _ _ (degreeCap v) (mergedCap v) tag

end OnlineReachabilityPreservers
