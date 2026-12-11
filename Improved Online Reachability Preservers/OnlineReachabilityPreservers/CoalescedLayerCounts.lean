import OnlineReachabilityPreservers.LayerSupportGluing

/-! Exact support and degree counts when layer copies of a vertex are merged. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- The same original label may use the same new tag in several layers. -/
def coalescedVertexEmbedding {V C : Type*} (merge : V → C → C) (c : C) : V ↪ V ×ₗ C :=
  ⟨fun v => toLex (v, merge v c), fun _ _ same => congrArg (fun w => (ofLex w).1) same⟩

/-- Merge labels with the same new tag while retaining separate row pieces. -/
def coalescedListFamilies {I V C : Type*} (paths : C → I → List V) (merge : V → C → C)
    (i : I ×ₗ C) : List (V ×ₗ C) :=
  gluedListFamilies paths (coalescedVertexEmbedding merge) i

theorem mem_coalescedListFamilies {I V C : Type*} {paths : C → I → List V} {merge : V → C → C}
    {i : I ×ₗ C} {w : V ×ₗ C} :
    w ∈ coalescedListFamilies paths merge i ↔
      (ofLex w).1 ∈ paths (ofLex i).2 (ofLex i).1 ∧
      merge (ofLex w).1 (ofLex i).2 = (ofLex w).2 := by
  constructor
  · intro member
    obtain ⟨v, on, rfl⟩ := List.mem_map.mp member
    exact ⟨on, rfl⟩
  · rintro ⟨on, tag⟩
    exact List.mem_map.mpr ⟨(ofLex w).1, on, ofLex.injective (Prod.ext rfl tag)⟩

/-- A merged label collects the incidence degrees of all of its preimage
copies, counted in separate row families. -/
theorem coalescedListFamilies_degree {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (merge : V → C → C) (w : V ×ₗ C) :
    (occurrences (fun i => (coalescedListFamilies paths merge i).toFinset) w).card =
      ∑ c, if merge (ofLex w).1 c = (ofLex w).2 then
        (occurrences (fun i => (paths c i).toFinset) (ofLex w).1).card else 0 := by
  let rows := occurrences (fun i => (coalescedListFamilies paths merge i).toFinset) w
  let tag (i : I ×ₗ C) := (ofLex i).2
  have fiber (c : C) : (rows.filter (fun i => tag i = c)).card =
      if merge (ofLex w).1 c = (ofLex w).2 then
        (occurrences (fun i => (paths c i).toFinset) (ofLex w).1).card else 0 := by
    let copy : I ↪ I ×ₗ C :=
      ⟨fun i => toLex (i, c), fun _ _ same => congrArg (fun x => (ofLex x).1) same⟩
    let old := occurrences (fun i => (paths c i).toFinset) (ofLex w).1
    by_cases tagAt : merge (ofLex w).1 c = (ofLex w).2
    · have exactly : rows.filter (fun i => tag i = c) = old.map copy := by
        ext i
        simp only [rows, old, tag, mem_filter, mem_occurrences, List.mem_toFinset, mem_coalescedListFamilies, mem_map]
        constructor
        · rintro ⟨⟨on, _⟩, atColor⟩
          exact ⟨(ofLex i).1, by simpa only [atColor] using on,
            ofLex.injective (Prod.ext rfl atColor.symm)⟩
        · rintro ⟨j, on, rfl⟩
          exact ⟨⟨on, tagAt⟩, rfl⟩
      rw [ite_eq_left tagAt, exactly, card_map]
    · have empty : rows.filter (fun i => tag i = c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i h
        obtain ⟨on, atColor⟩ := mem_filter.mp h
        have onPath := List.mem_toFinset.mp
          ((mem_occurrences (marks := fun j => (coalescedListFamilies paths merge j).toFinset) (i := i)).mp on)
        have selected := (mem_coalescedListFamilies.mp onPath).2
        exact tagAt (by simpa only [tag, atColor] using selected)
      simp [tagAt, empty]
  change rows.card = _
  rw [card_eq_sum_card_fiberwise (f := tag) (t := (univ : Finset C)) (by simp)]
  exact sum_congr rfl (fun c _ => fiber c)

/-- Count a vertex once for every distinct new tag carried by an
occupied copy of that original vertex. -/
theorem coalescedListFamilies_activeVertices_card {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (merge : V → C → C) :
    (activeListVertices (coalescedListFamilies paths merge)).card =
      ∑ v, ((univ.filter (fun c =>
        0 < (occurrences (fun i => (paths c i).toFinset) v).card)).image (merge v)).card := by
  let active := activeListVertices (coalescedListFamilies paths merge)
  let parent (w : V ×ₗ C) := (ofLex w).1
  let colors (v : V) := univ.filter (fun c =>
    0 < (occurrences (fun i => (paths c i).toFinset) v).card)
  have member (w : V ×ₗ C) : w ∈ active ↔ (ofLex w).2 ∈ (colors (parent w)).image (merge (parent w)) := by
    constructor
    · intro activeW
      obtain ⟨j, _, on⟩ := mem_biUnion.mp activeW
      obtain ⟨inside, tag⟩ := mem_coalescedListFamilies.mp (List.mem_toFinset.mp on)
      exact mem_image.mpr ⟨(ofLex j).2, mem_filter.mpr ⟨mem_univ _,
        card_pos.mpr ⟨(ofLex j).1, mem_occurrences.mpr (List.mem_toFinset.mpr inside)⟩⟩, tag⟩
    · intro tagged
      obtain ⟨c, colored, tag⟩ := mem_image.mp tagged
      obtain ⟨i, member⟩ := card_pos.mp ((mem_filter.mp colored).2)
      exact mem_biUnion.mpr ⟨toLex (i, c), mem_univ _, List.mem_toFinset.mpr (mem_coalescedListFamilies.mpr
        ⟨List.mem_toFinset.mp ((mem_occurrences (i := i)).mp member), tag⟩)⟩
  change active.card = _
  rw [card_eq_sum_card_fiberwise (f := parent) (t := (univ : Finset V)) (by simp)]
  apply sum_congr rfl
  intro v _
  let copy : C ↪ V ×ₗ C :=
    ⟨fun c => toLex (v, c), fun _ _ eq => congrArg (fun x => (ofLex x).2) eq⟩
  have exactly : active.filter (fun x => parent x = v) = ((colors v).image (merge v)).map copy := by
    ext x
    simp only [mem_filter, member, mem_map]
    constructor
    · rintro ⟨on, base⟩
      refine ⟨(ofLex x).2, ?_, ofLex.injective (Prod.ext base.symm rfl)⟩
      simpa only [base] using on
    · rintro ⟨c, on, rfl⟩
      exact ⟨on, rfl⟩
  rw [exactly, card_map]

/-- Merging vertex copies does not change the number of nonempty row
pieces. -/
theorem coalescedListFamilies_activeIndices_card {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (merge : V → C → C) :
    (activeListIndices (coalescedListFamilies paths merge)).card =
      ∑ c, (activeListIndices (paths c)).card := by
  let occupied := activeListIndices (coalescedListFamilies paths merge)
  let tag (i : I ×ₗ C) := (ofLex i).2
  change occupied.card = _
  rw [card_eq_sum_card_fiberwise (f := tag) (t := (univ : Finset C)) (by simp)]
  apply sum_congr rfl
  intro c _
  let copy : I ↪ I ×ₗ C := ⟨fun i => toLex (i, c), fun _ _ eq => congrArg (fun x => (ofLex x).1) eq⟩
  have exactly : occupied.filter (fun i => tag i = c) = (activeListIndices (paths c)).map copy := by
    ext i
    have occupied_iff (j : I ×ₗ C) : j ∈ occupied ↔ (paths (ofLex j).2 (ofLex j).1) ≠ [] := by
      simp [occupied, activeListIndices, coalescedListFamilies, gluedListFamilies]
    rw [mem_filter, occupied_iff, mem_map]
    constructor
    · rintro ⟨on, atColor⟩
      exact ⟨(ofLex i).1, mem_filter.mpr ⟨mem_univ _, by simpa only [tag, atColor] using on⟩,
        ofLex.injective (Prod.ext rfl atColor.symm)⟩
    · rintro ⟨j, on, rfl⟩
      exact ⟨(mem_filter.mp on).2, rfl⟩
  rw [exactly, card_map]

/-- The actual mapped labels of each layer form its support for the
incidence-girth test. -/
def coalescedLayerSupports {I V C : Type*} [Fintype I]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (merge : V → C → C) (c : C) : List (V ×ₗ C) :=
  (activeListVertices (fun i => coalescedListFamilies paths merge (toLex (i, c)))).sort (· ≤ ·)

/-- The exact coalesced supports give an incidence-girth guard
for preserving either supplied bridge exclusion. -/
theorem coalescedListFamilies_admissible_of_girth {I V C : Type*} [Fintype I]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (merge : V → C → C) (simple : ∀ c i, (paths c i).Nodup)
    {k : ℕ} {half : Bool} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (girth : ((2 * k : ℕ) : ℕ∞) < (pathIncidenceGraph (coalescedLayerSupports paths merge)).egirth) :
    localOrderAdmissible half k (coalescedListFamilies paths merge) := by
  refine gluedListFamilies_admissible_of_girth paths (coalescedVertexEmbedding merge) simple
    (coalescedLayerSupports paths merge) ?_ allowed girth
  intro c i w member
  exact (mem_sort _).mpr (mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr member⟩)

/-- Merge within each original label and fit the resulting supports using
the rectangle estimate and peeling. The assumptions check merged degree
and support counts directly for a merged family whose exclusion has
already been established. -/
theorem frozen_of_admissible_coalesced_layers_with_room
    {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (merge : V → C → C) (simple : ∀ c i, (paths c i).Nodup)
    {half : Bool} {k n p M retention : ℕ}
    (admitted : localOrderAdmissible half k (coalescedListFamilies paths merge))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertexFit : 3 * (∑ v, ((univ.filter (fun c =>
      0 < (occurrences (fun i => (paths c i).toFinset) v).card)).image (merge v)).card) ≤ 4 * n)
    (rowFit : 3 * (∑ c, (activeListIndices (paths c)).card) ≤ 4 * p)
    (lengthCap : ∀ c i, (paths c i).length ≤ 4 * M / p)
    (degreeCap : ∀ v tag, (∑ c, if merge v c = tag then
      (occurrences (fun i => (paths c i).toFinset) v).card else 0) ≤ 4 * M / n)
    (massCap : (∑ c, ∑ i, (paths c i).length) ≤ M)
    (massFloor : 8 * (retention + 2) * M ≤ 9 * retention * (∑ c, ∑ i, (paths c i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let pieces := coalescedListFamilies paths merge
  have pieceSimple := gluedListFamilies_simple paths (coalescedVertexEmbedding merge) simple
  let compact := activeListPaths pieces
  have compactSimple := activeListPaths_simple pieces pieceSimple
  have compactLegal := activeListPaths_admissible pieces pieceSimple admitted
  have compactMass : (∑ i, (compact i).length) = ∑ c, ∑ i, (paths c i).length :=
    (activeListPaths_mass pieces pieceSimple).trans
      (gluedListFamilies_mass paths (coalescedVertexEmbedding merge))
  refine regularization_list_frozen_after_caps_with_room_of_mass compact compactSimple compactLegal
    hn hp dense long ?_ ?_ ?_ ?_ (compactMass.trans_le massCap) ?_
  · simpa only [Fintype.card_coe, pieces, coalescedListFamilies_activeVertices_card] using vertexFit
  · simpa only [Fintype.card_coe, pieces, coalescedListFamilies_activeIndices_card] using rowFit
  · intro i
    rw [activeListPaths_length pieces pieceSimple]
    simp only [pieces, coalescedListFamilies, gluedListFamilies, List.length_map]
    exact lengthCap _ _
  · intro v
    apply (activeListPaths_degree_le pieces v).trans
    simpa only [pieces, coalescedListFamilies_degree] using degreeCap (ofLex v.val).1 (ofLex v.val).2
  · rw [compactMass]
    exact massFloor

/-- Merge within each original label and fit the resulting supports using
the rectangle estimate and peeling. The assumptions check merged degree
and support counts directly, without requiring the chosen maps to be
injective across layers. -/
theorem frozen_of_coalesced_layers_with_room
    {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (merge : V → C → C) (simple : ∀ c i, (paths c i).Nodup)
    {half : Bool} {k n p M retention : ℕ} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (girth : ((2 * k : ℕ) : ℕ∞) < (pathIncidenceGraph (coalescedLayerSupports paths merge)).egirth)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertexFit : 3 * (∑ v, ((univ.filter (fun c =>
      0 < (occurrences (fun i => (paths c i).toFinset) v).card)).image (merge v)).card) ≤ 4 * n)
    (rowFit : 3 * (∑ c, (activeListIndices (paths c)).card) ≤ 4 * p)
    (lengthCap : ∀ c i, (paths c i).length ≤ 4 * M / p)
    (degreeCap : ∀ v tag, (∑ c, if merge v c = tag then
      (occurrences (fun i => (paths c i).toFinset) v).card else 0) ≤ 4 * M / n)
    (massCap : (∑ c, ∑ i, (paths c i).length) ≤ M)
    (massFloor : 8 * (retention + 2) * M ≤ 9 * retention * (∑ c, ∑ i, (paths c i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  frozen_of_admissible_coalesced_layers_with_room paths merge simple
    (coalescedListFamilies_admissible_of_girth paths merge simple allowed girth)
    hn hp dense long vertexFit rowFit lengthCap degreeCap massCap massFloor

end OnlineReachabilityPreservers
