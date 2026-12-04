import OnlineReachabilityPreservers.FullSevenSplitTriangleCover

/-! Compare shared original incidences with residual split-triangle pairs. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

variable {I J V : Type*} [DecidableEq V] [DecidableEq J]

/-- Only the two endpoints of the comparison split across pieces. -/
def SplitCyclicTriangle.closingPieceIncidences
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (triangle : SplitCyclicTriangle paths pieces parent) : Finset (J × V) :=
  {(triangle.closingStartPiece, triangle.x), (triangle.closingEndPiece, triangle.y)}

private theorem SplitCyclicTriangle.closingPieceIncidences_card
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (triangle : SplitCyclicTriangle paths pieces parent) :
    triangle.closingPieceIncidences.card = 2 :=
  card_pair (fun same => triangle.separated (congrArg Prod.fst same))

/-- An ordered charge is the parent of the split comparison and one
of the other two parents of a surviving split triangle. -/
noncomputable def splitCyclicTriangleRowPairs [Fintype I] (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Finset (I × I) := by
  classical
  exact univ.filter fun pair =>
    ∃ triangle : SplitCyclicTriangle paths pieces parent,
      pair.1 = parent triangle.closingEndPiece ∧
        (pair.2 = parent triangle.firstPiece ∨ pair.2 = parent triangle.secondPiece)

omit [DecidableEq J] in
/-- Deleting incidences from simple pieces can only remove pair charges. -/
theorem splitCyclicTriangleRowPairs_subset_of_sublist [Fintype I]
    {paths : I → List V} {pieces retained : J → List V} {parent : J → I}
    (simple : ∀ j, (pieces j).Nodup) (sub : ∀ j, (retained j).Sublist (pieces j)) :
    splitCyclicTriangleRowPairs paths retained parent ⊆ splitCyclicTriangleRowPairs paths pieces parent := by
  classical
  intro pair inside
  obtain ⟨_, triangle, closing, other⟩ := mem_filter.mp inside
  let lifted : SplitCyclicTriangle paths pieces parent := {
    triangle with
    xInStart := (sub _).subset triangle.xInStart
    yInEnd := (sub _).subset triangle.yInEnd
    first := listBefore_of_sublist (simple _) (sub _) triangle.first
    second := listBefore_of_sublist (simple _) (sub _) triangle.second
  }
  exact mem_filter.mpr ⟨mem_univ _, lifted, closing, other⟩

private theorem SplitCyclicTriangle.closing_contacts [Fintype I]
    {paths : I → List V} {pieces retained : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ j, (retained j).Sublist (pieces j))
    (triangle : SplitCyclicTriangle paths retained parent) :
    ∃ first last : SixStepRepeatContact paths pieces parent triangle.closingPieceIncidences,
      first.other ≠ last.other ∧
        (parent first.piece, first.other) ∈ splitCyclicTriangleRowPairs paths retained parent ∧
        (parent last.piece, last.other) ∈ splitCyclicTriangleRowPairs paths retained parent := by
  classical
  have pieceSimple := contiguous.simple_of_simple_source simple
  have project {j x y} (step : Before retained j x y) : Before paths (parent j) x y :=
    contiguous.project simple (listBefore_of_sublist (pieceSimple j) (sub j) step)
  have firstStep := project triangle.first
  have lastStep := project triangle.second
  let first : SixStepRepeatContact paths pieces parent triangle.closingPieceIncidences := {
    piece := triangle.closingEndPiece
    other := parent triangle.firstPiece
    label := triangle.y
    inSet := by simp [SplitCyclicTriangle.closingPieceIncidences]
    inPiece := (sub _).subset triangle.yInEnd
    inParent := triangle.closing.2.1
    inOther := firstStep.1
    cycle := ⟨triangle.firstDifferent, parent triangle.secondPiece, triangle.secondDifferent.symm,
      triangle.legsDifferent.symm, _, _, _, triangle.closing, Or.inl ⟨firstStep,lastStep⟩⟩
  }
  let last : SixStepRepeatContact paths pieces parent triangle.closingPieceIncidences := {
    piece := triangle.closingStartPiece
    other := parent triangle.secondPiece
    label := triangle.x
    inSet := by simp [SplitCyclicTriangle.closingPieceIncidences]
    inPiece := (sub _).subset triangle.xInStart
    inParent := triangle.sameClosingRow.symm ▸ triangle.closing.1
    inOther := lastStep.2.1
    cycle := triangle.sameClosingRow.symm ▸
      ⟨triangle.secondDifferent, parent triangle.firstPiece, triangle.firstDifferent.symm,
        triangle.legsDifferent, _, _, _, triangle.closing, Or.inr ⟨firstStep,lastStep⟩⟩
  }
  exact ⟨first, last, triangle.legsDifferent,
    mem_filter.mpr ⟨mem_univ _, triangle, rfl, Or.inl rfl⟩,
    mem_filter.mpr ⟨mem_univ _, triangle, triangle.sameClosingRow, Or.inr rfl⟩⟩

variable [DecidableEq I] [Fintype J] [Fintype V]

private noncomputable def SplitCyclicTriangle.retain_of_disjoint_mask
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup) (mask : Finset (I × V))
    (triangle : SplitCyclicTriangle paths pieces parent)
    (notCovered : Disjoint triangle.originalIncidences mask) :
    SplitCyclicTriangle paths (erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent mask)) parent := by
  let dropped := liftOriginalIncidenceMask pieces parent mask
  have alive {j x} (on : (parent j,x) ∈ triangle.originalIncidences) : (j,x) ∉ dropped := by
    intro gone
    exact disjoint_left.mp notCovered on (mem_filter.mp gone).2
  have pieceSimple := contiguous.simple_of_simple_source simple
  let retained : SplitCyclicTriangle paths (erasePieceIncidences pieces dropped) parent := {
    triangle with
    xInStart := mem_erasePieceIncidences.mpr ⟨triangle.xInStart,
      alive (by simp [SplitCyclicTriangle.originalIncidences])⟩
    yInEnd := mem_erasePieceIncidences.mpr ⟨triangle.yInEnd,
      alive (by simp [SplitCyclicTriangle.originalIncidences])⟩
    first := (before_erase_iff_surviving_endpoints (pieceSimple _)).mpr
      ⟨triangle.first, alive (by simp [SplitCyclicTriangle.originalIncidences]),
        alive (by simp [SplitCyclicTriangle.originalIncidences])⟩
    second := (before_erase_iff_surviving_endpoints (pieceSimple _)).mpr
      ⟨triangle.second, alive (by simp [SplitCyclicTriangle.originalIncidences]),
        alive (by simp [SplitCyclicTriangle.originalIncidences])⟩
  }
  exact retained

/-- Pay once for an initial original incidence mask, then use the
ordered row pairs of the split triangles that survive it. -/
theorem exists_split_cyclic_triangle_cover_of_residual_row_pairs [Fintype I]
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (initial : Finset (I × V)) :
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)
    ∃ deleted : Finset (I × V), initial ⊆ deleted ∧
      (∀ triangle : SplitCyclicTriangle paths pieces parent,
        (triangle.originalIncidences ∩ deleted).Nonempty) ∧
      deleted.card ≤ initial.card + (splitCyclicTriangleRowPairs paths kept parent).card := by
  classical
  let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)
  let family := (univ : Finset (Finset (J × V))).filter fun selected =>
    ∃ triangle : SplitCyclicTriangle paths kept parent, selected = triangle.closingPieceIncidences
  have size {s : Finset (J × V)} (on : s ∈ family) : s.card = 2 := by
    obtain ⟨triangle, rfl⟩ := (mem_filter.mp on).2
    exact triangle.closingPieceIncidences_card
  obtain ⟨packing, eligible, disjoint, _, hits, charge⟩ :=
    exists_maximum_disjoint_pattern_packing family 2
      (fun s on => card_pos.mp (by rw [size on]; decide)) (fun s on => (size on).le)
  have bound : 2*packing.card ≤ (splitCyclicTriangleRowPairs paths kept parent).card := by
    apply twice_disjoint_contact_packing_le_row_pairs contiguous (@unique) _ packing disjoint
    rintro ⟨s, on⟩
    obtain ⟨triangle, rfl⟩ := (mem_filter.mp (eligible on)).2
    exact triangle.closing_contacts contiguous simple (erasePieceIncidences_sublist _ _)
  let marked := (packing.biUnion id).image fun cell => (parent cell.1, cell.2)
  have markedCost : marked.card ≤ (splitCyclicTriangleRowPairs paths kept parent).card :=
    (card_image_le.trans charge).trans bound
  refine ⟨initial ∪ marked, subset_union_left, ?_, (card_union_le _ _).trans (Nat.add_le_add_left markedCost _)⟩
  intro triangle
  by_cases prior : Disjoint triangle.originalIncidences initial
  · let survivor := triangle.retain_of_disjoint_mask contiguous simple initial prior
    have eligibleSurvivor : survivor.closingPieceIncidences ∈ family :=
      mem_filter.mpr ⟨mem_univ _, survivor, rfl⟩
    obtain ⟨cell, removed⟩ := hits survivor.closingPieceIncidences eligibleSurvivor
    obtain ⟨corner, selected⟩ := mem_inter.mp removed
    refine ⟨(parent cell.1, cell.2), mem_inter.mpr ⟨?_, ?_⟩⟩
    · change cell ∈ triangle.closingPieceIncidences at corner
      rcases mem_insert.mp corner with rfl | eq
      · simp [SplitCyclicTriangle.originalIncidences]
      · obtain rfl := mem_singleton.mp eq
        simp [SplitCyclicTriangle.originalIncidences]
    · exact mem_union_right _ (mem_image.mpr ⟨cell, selected, rfl⟩)
  · obtain ⟨cell, found⟩ := not_disjoint_iff_nonempty_inter.mp prior
    obtain ⟨on, gone⟩ := mem_inter.mp found
    exact ⟨cell, mem_inter.mpr ⟨on, mem_union_left _ gone⟩⟩

/-- Shared original incidences and the remaining ordered pairs can
jointly pay the cutoff-seven repair budget at fixed consecutive cuts. -/
theorem regularization_list_frozen_full_seven_of_residual_triangle_pairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (cuts : Finset (PackedBoundary paths)) (cutCount : 31*cuts.card ≤ 16*p)
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (initial : Finset (Fin p × Fin n))
    (cost :
      let pieces := packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      5*(initial.card + (splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes (fun _ _ => rfl) cuts
  obtain ⟨deleted, _, cover, bound⟩ :=
    exists_split_cyclic_triangle_cover_of_residual_row_pairs contiguous simple (@unique) initial
  exact regularization_list_frozen_full_seven_of_split_triangle_cover paths simple (@unique) free
    hn hp dense long cuts cutCount width deleted cover ((Nat.mul_le_mul_left 5 bound).trans cost)
/-- Distinct nonempty inputs admit a distinct nonempty frozen
witness under the same combined incidence and pair budget. -/
theorem regularization_literal_frozen_full_seven_of_residual_triangle_pairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (cuts : Finset (PackedBoundary paths)) (cutCount : 31*cuts.card ≤ 16*p)
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (initial : Finset (Fin p × Fin n))
    (cost :
      let pieces := packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      5*(initial.card + (splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_residual_triangle_pairs paths simple (@unique) free
        hn hp dense long cuts cutCount width initial cost


end OnlineReachabilityPreservers
