import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import OnlineReachabilityPreservers.CoalescedLayerCounts

/-! Choose safe mergers by selecting a forest of layer-label incidences. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Identify exactly the chosen copies of each label, using the least
chosen layer as the common tag. All other copies keep their tags. -/
def forestMergeTags {V C : Type*} [LinearOrder C] (chosen : V → Finset C) (v : V) (c : C) : C :=
  if hc : c ∈ chosen v then (chosen v).min' ⟨c, hc⟩ else c

private theorem forestMergeTags_mem {V C : Type*} [LinearOrder C] (chosen : V → Finset C)
    {v : V} {c : C} (on : c ∈ chosen v) : forestMergeTags chosen v c ∈ chosen v := by
  simp only [forestMergeTags, dite_eq_left on]
  exact min'_mem _ _

private theorem forestMergeTags_same {V C : Type*} [LinearOrder C] (chosen : V → Finset C)
    {v : V} {c d : C} (hc : c ∈ chosen v) (hd : d ∈ chosen v) :
    forestMergeTags chosen v c = forestMergeTags chosen v d := by
  simp [forestMergeTags, hc, hd]

private theorem forestMergeTags_selected_of_same {V C : Type*} [LinearOrder C]
    (chosen : V → Finset C) {v : V} {c d : C} (apart : c ≠ d)
    (same : forestMergeTags chosen v c = forestMergeTags chosen v d) :
    c ∈ chosen v ∧ d ∈ chosen v := by
  by_cases hc : c ∈ chosen v <;> by_cases hd : d ∈ chosen v
  · exact ⟨hc, hd⟩
  · have moved : forestMergeTags chosen v d ∈ chosen v := same ▸ forestMergeTags_mem chosen hc
    exact (hd (by simpa only [forestMergeTags, dite_eq_right hd] using moved)).elim
  · have moved : forestMergeTags chosen v c ∈ chosen v := same.symm ▸ forestMergeTags_mem chosen hd
    exact (hc (by simpa only [forestMergeTags, dite_eq_right hc] using moved)).elim
  · exact (apart (by simpa [forestMergeTags, hc, hd] using same)).elim

/-- The list of original labels selected for an owner in the forest. -/
def chosenLayerSupports {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
    (chosen : V → Finset C) (c : C) : List V :=
  (univ.filter (fun v => c ∈ chosen v)).sort (· ≤ ·)

/-- A forest containing the occupied chosen incidences suffices for
acyclicity of the merged support. The choices may also include copies
that never occur in any row. -/
theorem coalescedLayerSupports_acyclic_of_supported_chosen_forest {I V C : Type*}
    [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (chosen guard : V → Finset C)
    (includeOccupied : ∀ c i v, v ∈ paths c i → c ∈ chosen v → c ∈ guard v)
    (acyclic : (pathIncidenceGraph (chosenLayerSupports guard)).IsAcyclic) :
    (pathIncidenceGraph (coalescedLayerSupports paths (forestMergeTags chosen))).IsAcyclic := by
  classical
  let support := coalescedLayerSupports paths (forestMergeTags chosen)
  let G := pathIncidenceGraph support
  let F := pathIncidenceGraph (chosenLayerSupports guard)
  intro x cycle isCycle
  have neighbor {c : C} {w : V ×ₗ C} (on : w ∈ support c) :
      (∃ i, (ofLex w).1 ∈ paths c i) ∧
        forestMergeTags chosen (ofLex w).1 c = (ofLex w).2 := by
    have active := (mem_sort _).mp on
    obtain ⟨i, _, member⟩ := mem_biUnion.mp active
    obtain ⟨rowMember, tag⟩ := mem_coalescedListFamilies.mp (List.mem_toFinset.mp member)
    exact ⟨⟨i, rowMember⟩, tag⟩
  have neighborTag {c : C} {w : V ×ₗ C} (on : w ∈ support c) :
      forestMergeTags chosen (ofLex w).1 c = (ofLex w).2 := (neighbor on).2
  have adjCases {w : V ×ₗ C} {a : C ⊕ (V ×ₗ C)} (edge : G.Adj (.inr w) a) :
      ∃ c, a = .inl c ∧ w ∈ support c := by
    cases a with
    | inl c => exact ⟨c, rfl, edge⟩
    | inr _ => exact edge.elim
  have chosenNeighbors {w : V ×ₗ C} (on : Sum.inr w ∈ cycle.support) :
      ∃ c d, c ≠ d ∧ w ∈ support c ∧ w ∈ support d := by
    let atW := cycle.rotate (.inr w) on
    have isAtW : atW.IsCycle := isCycle.rotate on
    obtain ⟨c, first, cs⟩ := adjCases (atW.adj_snd isAtW.not_nil)
    obtain ⟨d, last, ds⟩ := adjCases ((atW.adj_penultimate isAtW.not_nil).symm)
    refine ⟨c, d, fun eq => isAtW.snd_ne_penultimate ?_, cs, ds⟩
    rw [first, last, eq]
  have selectedAt {w : V ×ₗ C} {c : C} (on : Sum.inr w ∈ cycle.support) (member : w ∈ support c) :
      c ∈ chosen (ofLex w).1 := by
    obtain ⟨a, b, apart, sa, sb⟩ := chosenNeighbors on
    by_cases same : c = a
    · rw [same]
      exact (forestMergeTags_selected_of_same chosen apart ((neighborTag sa).trans (neighborTag sb).symm)).1
    · exact (forestMergeTags_selected_of_same chosen same ((neighborTag member).trans (neighborTag sa).symm)).1
  let project (v : C ⊕ (V ×ₗ C)) : C ⊕ V := v.map id (fun w => (ofLex w).1)
  have injectiveOn (a b : C ⊕ (V ×ₗ C)) (ha : a ∈ cycle.support) (hb : b ∈ cycle.support)
      (same : project a = project b) : a = b := by
    cases a with
    | inl c =>
      cases b with
      | inl d => simpa [project] using same
      | inr _ => cases same
    | inr u =>
      cases b with
      | inl _ => cases same
      | inr v =>
        have parentEq : (ofLex u).1 = (ofLex v).1 := Sum.inr.inj same
        obtain ⟨c, _, _, uc, _⟩ := chosenNeighbors ha
        obtain ⟨d, _, _, vd, _⟩ := chosenNeighbors hb
        have first := selectedAt ha uc
        have second := selectedAt hb vd
        have tagEq : (ofLex u).2 = (ofLex v).2 := calc
          _ = forestMergeTags chosen (ofLex u).1 c := (neighborTag uc).symm
          _ = forestMergeTags chosen (ofLex u).1 d := forestMergeTags_same chosen first (parentEq.symm ▸ second)
          _ = forestMergeTags chosen (ofLex v).1 d := by rw [parentEq]
          _ = _ := neighborTag vd
        exact congrArg Sum.inr (ofLex.injective (Prod.ext parentEq tagEq))
  have relabelAdj {a b : C ⊕ (V ×ₗ C)}
      (ha : a ∈ cycle.support) (hb : b ∈ cycle.support) (edge : G.Adj a b) :
      F.Adj (project a) (project b) := by
    have selectedSupport {c w} (on : Sum.inr w ∈ cycle.support)
        (member : w ∈ support c) : (ofLex w).1 ∈ chosenLayerSupports guard c := by
      obtain ⟨i, onRow⟩ := (neighbor member).1
      exact (mem_sort _).mpr (mem_filter.mpr ⟨mem_univ _, includeOccupied c i _ onRow (selectedAt on member)⟩)
    cases a with
    | inl c =>
      cases b with
      | inl _ => exact edge.elim
      | inr w => exact selectedSupport hb edge
    | inr w =>
      cases b with
      | inl c => exact selectedSupport ha edge
      | inr _ => exact edge.elim
  let f : cycle.toSubgraph.coe →g F :=
    ⟨fun v => project v.val, fun {a b} edge => relabelAdj
      (cycle.mem_verts_toSubgraph.mp a.property) (cycle.mem_verts_toSubgraph.mp b.property)
      (cycle.toSubgraph.adj_sub edge)⟩
  have injF : Function.Injective f := by
    intro a b same
    exact Subtype.ext (injectiveOn a.val b.val (cycle.mem_verts_toSubgraph.mp a.property)
      (cycle.mem_verts_toSubgraph.mp b.property) same)
  have liftCycle : cycle.mapToSubgraph.IsCycle :=
    Walk.IsCycle.of_map (cycle.map_mapToSubgraph_hom.symm ▸ isCycle)
  exact acyclic _ (liftCycle.map injF)

/-- If the chosen merger incidences form a forest, the actual support
graph after the identifications has no cycle. Unchosen copies are
pendant labels and every cycle through chosen copies would project
injectively to a cycle of the chosen graph. -/
theorem coalescedLayerSupports_acyclic_of_chosen_forest {I V C : Type*}
    [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (chosen : V → Finset C)
    (acyclic : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic) :
    (pathIncidenceGraph (coalescedLayerSupports paths (forestMergeTags chosen))).IsAcyclic :=
  coalescedLayerSupports_acyclic_of_supported_chosen_forest paths chosen chosen
    (fun _ _ _ _ member => member) acyclic

/-- Selecting a forest of incidence edges suffices to choose safe vertex
identifications at every cutoff in either bridge mode. -/
theorem forestMergedListFamilies_admissible {I V C : Type*} [Fintype I] [Fintype V]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (chosen : V → Finset C) (simple : ∀ c i, (paths c i).Nodup)
    {k : ℕ} {half : Bool} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (acyclic : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic) :
    localOrderAdmissible half k (coalescedListFamilies paths (forestMergeTags chosen)) := by
  apply coalescedListFamilies_admissible_of_girth paths _ simple allowed
  rw [(coalescedLayerSupports_acyclic_of_chosen_forest paths chosen acyclic).egirth_eq_top]
  exact ENat.natCast_lt_top _

private theorem forestMergeTags_image_card {V C : Type*} [LinearOrder C]
    (chosen : V → Finset C) (v : V) (active : Finset C) :
    (active.image (forestMergeTags chosen v)).card =
      active.card - ((active ∩ chosen v).card - 1) := by
  classical
  by_cases hasChosen : (active ∩ chosen v).Nonempty
  · obtain ⟨d, hd⟩ := hasChosen
    let rep := forestMergeTags chosen v d
    have repChosen : rep ∈ chosen v := forestMergeTags_mem chosen (mem_inter.mp hd).2
    have imageEq : active.image (forestMergeTags chosen v) = (active \ chosen v) ∪ {rep} := by
      ext tag
      constructor
      · rintro h
        obtain ⟨c, on, rfl⟩ := mem_image.mp h
        by_cases selected : c ∈ chosen v
        · exact mem_union_right _ (mem_singleton.mpr (forestMergeTags_same chosen selected (mem_inter.mp hd).2))
        · have whereAt : forestMergeTags chosen v c = c := by simp [forestMergeTags, selected]
          rw [whereAt]
          exact mem_union_left _ (mem_sdiff.mpr ⟨on, selected⟩)
      · intro h
        rcases mem_union.mp h with outside | central
        · obtain ⟨on, none⟩ := mem_sdiff.mp outside
          exact mem_image.mpr ⟨tag, on, by simp [forestMergeTags, none]⟩
        · exact mem_image.mpr ⟨d, (mem_inter.mp hd).1, (mem_singleton.mp central).symm⟩
    have apart : Disjoint (active \ chosen v) ({rep} : Finset C) := by
      apply Finset.disjoint_left.mpr
      intro c outside singleton
      obtain rfl := mem_singleton.mp singleton
      exact (mem_sdiff.mp outside).2 repChosen
    rw [imageEq, card_union_of_disjoint apart, card_singleton]
    have counts := card_sdiff_add_card_inter active (chosen v)
    have positive := card_pos.mpr ⟨d, hd⟩
    omega
  · have outside (c : C) (on : c ∈ active) : c ∉ chosen v :=
      fun selected => hasChosen ⟨c, mem_inter.mpr ⟨on, selected⟩⟩
    have idOn : (active.image (forestMergeTags chosen v)) = active := by
      calc
        _ = active.image id := Finset.image_congr fun c on => by simp [forestMergeTags, outside c on]
        _ = _ := Finset.image_id
    rw [idOn, not_nonempty_iff_eq_empty.mp hasChosen]
    simp

/-- A merger removes one fewer than the positive number of selected
occupied copies of a label, and zero copies if that number is zero. -/
theorem forestMergedListFamilies_activeVertices_card {I V C : Type*}
    [Fintype I] [Fintype V] [Fintype C] [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (chosen : V → Finset C) :
    let active (v : V) := univ.filter (fun c => 0 < (occurrences (fun i => (paths c i).toFinset) v).card)
    (activeListVertices (coalescedListFamilies paths (forestMergeTags chosen))).card =
      ∑ v, ((active v).card - (((active v) ∩ chosen v).card - 1)) := by
  classical
  dsimp only
  rw [coalescedListFamilies_activeVertices_card]
  exact sum_congr rfl (fun v _ => forestMergeTags_image_card chosen v _)

/-- Each occupied output tag has one ordinary degree or the sum of the
chosen loads. The bound also covers tags with no output occurrences
and representatives with zero own load. -/
theorem forestMergeTags_degree_cap {V C : Type*} [Fintype C] [LinearOrder C]
    (chosen : V → Finset C) (v : V) (load : C → ℕ) (cap : ℕ)
    (alone : ∀ c, load c ≤ cap) (merged : ∑ c ∈ chosen v, load c ≤ cap) (tag : C) :
    (∑ c, if forestMergeTags chosen v c = tag then load c else 0) ≤ cap := by
  classical
  by_cases on : tag ∈ chosen v
  · rw [← Finset.sum_filter]
    apply (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)).trans merged
    intro c h
    have maps := (mem_filter.mp h).2
    by_contra notSelected
    have equal : c = tag := by simpa [forestMergeTags, notSelected] using maps
    exact notSelected (equal.symm ▸ on)
  · have condition (c : C) : forestMergeTags chosen v c = tag ↔ c = tag := by
      constructor
      · intro eq
        by_cases selected : c ∈ chosen v
        · exact (on (eq ▸ forestMergeTags_mem chosen selected)).elim
        · simpa [forestMergeTags, selected] using eq
      · rintro rfl
        simp [forestMergeTags, on]
    simp only [condition]
    rw [Finset.sum_ite_eq']
    simpa using alone tag

/-- A selected forest of merge incidences reduces the occupied supports
by the exact copy savings. If those supports and the individual and
merged degrees meet the rectangle and peeling inputs, the resulting
cleaning gives the original budgets and caps in either bridge mode. -/
theorem frozen_of_forest_merged_layers_with_room
    {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (chosen : V → Finset C) (simple : ∀ c i, (paths c i).Nodup)
    {half : Bool} {k n p M retention : ℕ} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (acyclic : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertexFit : 3 * (∑ v,
      let active := univ.filter (fun c => 0 < (occurrences (fun i => (paths c i).toFinset) v).card)
      active.card - ((active ∩ chosen v).card - 1)) ≤ 4 * n)
    (rowFit : 3 * (∑ c, (activeListIndices (paths c)).card) ≤ 4 * p)
    (lengthCap : ∀ c i, (paths c i).length ≤ 4 * M / p)
    (degreeCap : ∀ v c, (occurrences (fun i => (paths c i).toFinset) v).card ≤ 4 * M / n)
    (mergedCap : ∀ v, (∑ c ∈ chosen v, (occurrences (fun i => (paths c i).toFinset) v).card) ≤ 4 * M / n)
    (massCap : (∑ c, ∑ i, (paths c i).length) ≤ M)
    (massFloor : 8 * (retention + 2) * M ≤ 9 * retention * (∑ c, ∑ i, (paths c i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have girth : ((2 * k : ℕ) : ℕ∞) <
      (pathIncidenceGraph (coalescedLayerSupports paths (forestMergeTags chosen))).egirth := by
    rw [(coalescedLayerSupports_acyclic_of_chosen_forest paths chosen acyclic).egirth_eq_top]
    exact ENat.natCast_lt_top _
  refine frozen_of_coalesced_layers_with_room paths (forestMergeTags chosen) simple allowed girth
    hn hp dense long ?_ rowFit lengthCap ?_ massCap massFloor
  · rw [← coalescedListFamilies_activeVertices_card, forestMergedListFamilies_activeVertices_card]
    exact vertexFit
  · intro v tag
    exact forestMergeTags_degree_cap chosen v _ _ (degreeCap v) (mergedCap v) tag

end OnlineReachabilityPreservers
