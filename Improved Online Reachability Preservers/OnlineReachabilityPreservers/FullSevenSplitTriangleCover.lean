import OnlineReachabilityPreservers.FullSevenRepeatContacts

/-! Cover the cyclic cores of cutoff-seven split obstructions using
incidences in the original rows. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

variable {I J V : Type*} [DecidableEq V]

/-- The closing comparison is on one original row but its endpoints
are in separate pieces. Both other comparisons already fit their pieces. -/
structure SplitCyclicTriangle (paths : I → List V) (pieces : J → List V) (parent : J → I) where
  closingStartPiece : J
  closingEndPiece : J
  firstPiece : J
  secondPiece : J
  x : V
  y : V
  z : V
  separated : closingStartPiece ≠ closingEndPiece
  sameClosingRow : parent closingStartPiece = parent closingEndPiece
  firstDifferent : parent closingEndPiece ≠ parent firstPiece
  secondDifferent : parent closingEndPiece ≠ parent secondPiece
  legsDifferent : parent firstPiece ≠ parent secondPiece
  xInStart : x ∈ pieces closingStartPiece
  yInEnd : y ∈ pieces closingEndPiece
  closing : Before paths (parent closingEndPiece) x y
  first : Before pieces firstPiece y z
  second : Before pieces secondPiece z x

/-- For the split triangle to come from a repeated row, the earlier
closing endpoint must extend forward and the later one backward in
their own pieces. -/
def SplitCyclicTriangle.HasClosingExtensions {paths : I → List V} {pieces : J → List V}
    {parent : J → I} (triangle : SplitCyclicTriangle paths pieces parent) : Prop :=
  (∃ w, Before pieces triangle.closingStartPiece triangle.x w) ∧
  (∃ u, Before pieces triangle.closingEndPiece u triangle.y)

variable [DecidableEq I]

/-- A chosen initial mask may already erase an extension of the triangle.
The remaining test requires one surviving further endpoint in each
closing piece. -/
def SplitCyclicTriangle.HasClosingExtensionsOutside {paths : I → List V} {pieces : J → List V}
    {parent : J → I} (triangle : SplitCyclicTriangle paths pieces parent)
    (initial : Finset (I × V)) : Prop :=
  (∃ w, Before pieces triangle.closingStartPiece triangle.x w ∧
    (parent triangle.closingStartPiece, w) ∉ initial) ∧
  (∃ u, Before pieces triangle.closingEndPiece u triangle.y ∧
    (parent triangle.closingEndPiece, u) ∉ initial)

variable [DecidableEq J] [Fintype J]

/-- The six original incidence cells of a split cyclic triangle. -/
def SplitCyclicTriangle.originalIncidences {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (triangle : SplitCyclicTriangle paths pieces parent) : Finset (I × V) :=
  {(parent triangle.closingStartPiece, triangle.x), (parent triangle.closingEndPiece, triangle.y),
    (parent triangle.firstPiece, triangle.y), (parent triangle.firstPiece, triangle.z),
    (parent triangle.secondPiece, triangle.z), (parent triangle.secondPiece, triangle.x)}

omit [DecidableEq J] [Fintype J] in
/-- An original mask removing all directed triangles covers every
split triangle in any disjoint consecutive partition. -/
theorem splitCyclicTriangle_originalIncidences_hit_of_no_directed_triangle
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    (deleted : Finset (I × V))
    (absent : IsEmpty (DirectedRowTriangle (erasePieceIncidences paths deleted)))
    (triangle : SplitCyclicTriangle paths pieces parent) :
    (triangle.originalIncidences ∩ deleted).Nonempty := by
  by_contra none
  have keep {row v} (on : (row,v) ∈ triangle.originalIncidences) : (row,v) ∉ deleted := by
    intro hit
    exact none ⟨(row,v), Finset.mem_inter.mpr ⟨on,hit⟩⟩
  have survives {i x y} (h : Before paths i x y) (xKeep : (i,x) ∉ deleted) (yKeep : (i,y) ∉ deleted) :
      Before (erasePieceIncidences paths deleted) i x y :=
    (before_erase_iff_surviving_endpoints (simple i)).mpr ⟨h, xKeep, yKeep⟩
  have closeFirst : (parent triangle.closingEndPiece,triangle.x) ∈ triangle.originalIncidences := by
    simp [SplitCyclicTriangle.originalIncidences, triangle.sameClosingRow]
  exact absent.false (DirectedRowTriangle.ofSteps triangle.firstDifferent triangle.secondDifferent
    triangle.legsDifferent (survives triangle.closing (keep closeFirst)
      (keep (by simp [SplitCyclicTriangle.originalIncidences])))
    (survives (contiguous.project simple triangle.first)
      (keep (by simp [SplitCyclicTriangle.originalIncidences]))
      (keep (by simp [SplitCyclicTriangle.originalIncidences])))
    (survives (contiguous.project simple triangle.second)
      (keep (by simp [SplitCyclicTriangle.originalIncidences]))
      (keep (by simp [SplitCyclicTriangle.originalIncidences]))))

variable [Fintype V]

/-- Delete an original incidence from the piece containing it. -/
noncomputable def liftOriginalIncidenceMask (pieces : J → List V) (parent : J → I)
    (deleted : Finset (I × V)) : Finset (J × V) :=
  (pieceIncidences pieces univ).filter fun cell => (parent cell.1, cell.2) ∈ deleted

omit [DecidableEq J] in
private theorem mem_liftOriginalIncidenceMask {pieces : J → List V} {parent : J → I}
    {deleted : Finset (I × V)} {j : J} {x : V} :
    (j,x) ∈ liftOriginalIncidenceMask pieces parent deleted ↔ x ∈ pieces j ∧ (parent j,x) ∈ deleted := by
  simp [liftOriginalIncidenceMask, mem_pieceIncidences]

/-- The original charge does not duplicate across disjoint pieces. -/
theorem liftOriginalIncidenceMask_card_le {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (deleted : Finset (I × V)) :
    (liftOriginalIncidenceMask pieces parent deleted).card ≤ deleted.card := by
  let selected := liftOriginalIncidenceMask pieces parent deleted
  let charge (cell : selected) : deleted :=
    ⟨(parent cell.val.1, cell.val.2), by
      have on := cell.property
      change cell.val ∈ (pieceIncidences pieces univ).filter
        (fun c => (parent c.1,c.2) ∈ deleted) at on
      exact (mem_filter.mp on).2⟩
  have injective : Function.Injective charge := by
    rintro ⟨⟨a,x⟩, onA⟩ ⟨⟨b,y⟩, onB⟩ equal
    have parents := congrArg Prod.fst (congrArg Subtype.val equal)
    have labels := congrArg Prod.snd (congrArg Subtype.val equal)
    change parent a = parent b at parents
    change x = y at labels
    subst y
    have abc : a = b := by
      by_contra ne
      exact contiguous.2 ne parents (mem_liftOriginalIncidenceMask.mp onA).1
        (mem_liftOriginalIncidenceMask.mp onB).1
    subst b
    rfl
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective charge injective


omit [DecidableEq J] in
/-- Hit a six-step repeat either at an erased extension vertex or by
covering its split triangle while both closing extensions survive. -/
theorem hitsSixStepRepeats_of_cover_masked_extended_split_triangles
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (initial added : Finset (I × V))
    (covers : ∀ triangle : SplitCyclicTriangle paths pieces parent, triangle.HasClosingExtensionsOutside initial →
      (triangle.originalIncidences ∩ (initial ∪ added)).Nonempty) :
    HitsSixStepRepeats paths pieces parent (liftOriginalIncidenceMask pieces parent (initial ∪ added)) := by
  classical
  rintro river arc x y w ⟨a, small, same⟩ riverStep kept
  have riverOld := contiguous.project simple riverStep
  have freeSix : BridgeFree (Before paths) 6 := fun d bound => free (by omega)
  have noShort := noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) freeSix le_rfl
  have shortest {q} (walk : OtherRowWalk paths (parent river) x y q) : 6 ≤ q := by
    by_contra! shorter
    exact (noShort (by omega) riverOld).false walk
  obtain ⟨neFirst, neSecond, neLegs, closes⟩ :=
    shortest_otherRowWalk_cyclic_core_of_repeat_three w (fun walk => shortest walk)
      (@unique) (by omega) same
  let cEnd : Fin 6 := ⟨a, by omega⟩
  let first : Fin 6 := ⟨a+1, by omega⟩
  let second : Fin 6 := ⟨a+2, by omega⟩
  let cStart : Fin 6 := ⟨a+3, by omega⟩
  have firstCompare : Before pieces (arc first) (w.vertex (a+1)) (w.vertex (a+2)) := by
    simpa [first, Nat.add_assoc] using (kept first).2
  have secondCompare : Before pieces (arc second) (w.vertex (a+2)) (w.vertex (a+3)) := by
    simpa [second, Nat.add_assoc, show 2+1=3 by decide] using (kept second).2
  let tri : SplitCyclicTriangle paths pieces parent := {
    closingStartPiece := arc cStart
    closingEndPiece := arc cEnd
    firstPiece := arc first
    secondPiece := arc second
    x := w.vertex (a+3)
    y := w.vertex (a+1)
    z := w.vertex (a+2)
    separated := by
      intro equal
      have positions := congrArg Fin.val (arc.injective equal)
      change a+3 = a at positions
      omega
    sameClosingRow := (kept cStart).1.trans (same.symm.trans (kept cEnd).1.symm)
    firstDifferent := by rw [(kept cEnd).1, (kept first).1]; exact neFirst
    secondDifferent := by rw [(kept cEnd).1, (kept second).1]; exact neSecond
    legsDifferent := by rw [(kept first).1, (kept second).1]; exact neLegs
    xInStart := (kept cStart).2.1
    yInEnd := (kept cEnd).2.2.1
    closing := (kept cEnd).1 ▸ closes
    first := firstCompare
    second := secondCompare
  }
  by_cases startErased : (parent (arc cStart), w.vertex (cStart.val+1)) ∈ initial
  · exact Or.inr (Or.inr ⟨cStart, Or.inr (mem_liftOriginalIncidenceMask.mpr
      ⟨(kept cStart).2.2.1, mem_union_left _ startErased⟩)⟩)
  by_cases endErased : (parent (arc cEnd), w.vertex cEnd.val) ∈ initial
  · exact Or.inr (Or.inr ⟨cEnd, Or.inl (mem_liftOriginalIncidenceMask.mpr
      ⟨(kept cEnd).2.1, mem_union_left _ endErased⟩)⟩)
  obtain ⟨cell, hit⟩ := covers tri ⟨⟨_, (kept cStart).2, startErased⟩, ⟨_, (kept cEnd).2, endErased⟩⟩
  obtain ⟨inTriangle, chosen⟩ := mem_inter.mp hit
  right
  right
  simp only [SplitCyclicTriangle.originalIncidences, mem_insert, mem_singleton] at inTriangle
  rcases inTriangle with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨cStart, Or.inl (mem_liftOriginalIncidenceMask.mpr ⟨tri.xInStart, chosen⟩)⟩
  · exact ⟨cEnd, Or.inr (mem_liftOriginalIncidenceMask.mpr ⟨tri.yInEnd, chosen⟩)⟩
  · exact ⟨first, Or.inl (mem_liftOriginalIncidenceMask.mpr ⟨tri.first.1, chosen⟩)⟩
  · have found := mem_liftOriginalIncidenceMask.mpr ⟨tri.first.2.1, chosen⟩
    exact ⟨first, Or.inr (by simpa [first, Nat.add_assoc] using found)⟩
  · exact ⟨second, Or.inl (mem_liftOriginalIncidenceMask.mpr ⟨tri.second.1, chosen⟩)⟩
  · have found := mem_liftOriginalIncidenceMask.mpr ⟨tri.second.2.1, chosen⟩
    exact ⟨second, Or.inr (by simpa [second, Nat.add_assoc, show 2+1=3 by decide] using found)⟩

omit [DecidableEq J] in
/-- Without an initial mask, the extension test is the original one. -/
theorem hitsSixStepRepeats_of_cover_extended_split_triangles
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (I × V))
    (covers : ∀ triangle : SplitCyclicTriangle paths pieces parent, triangle.HasClosingExtensions →
      (triangle.originalIncidences ∩ deleted).Nonempty) :
    HitsSixStepRepeats paths pieces parent (liftOriginalIncidenceMask pieces parent deleted) := by
  have covers' (triangle : SplitCyclicTriangle paths pieces parent)
      (outside : triangle.HasClosingExtensionsOutside ∅) :
      (triangle.originalIncidences ∩ (∅ ∪ deleted)).Nonempty := by
    obtain ⟨⟨w, forward, _⟩, ⟨u, backward, _⟩⟩ := outside
    simpa using covers triangle ⟨⟨w, forward⟩, ⟨u, backward⟩⟩
  simpa using hitsSixStepRepeats_of_cover_masked_extended_split_triangles contiguous simple
    (@unique) free ∅ deleted covers'

omit [DecidableEq J] in
/-- A cover of all split triangles also covers those with both extensions. -/
theorem hitsSixStepRepeats_of_cover_split_cyclic_triangles
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (I × V))
    (covers : ∀ triangle : SplitCyclicTriangle paths pieces parent,
      (triangle.originalIncidences ∩ deleted).Nonempty) :
    HitsSixStepRepeats paths pieces parent (liftOriginalIncidenceMask pieces parent deleted) :=
  hitsSixStepRepeats_of_cover_extended_split_triangles contiguous simple (@unique) free deleted
    (fun triangle _ => covers triangle)

/-- An original incidence cover for split triangles costs at most its
cardinality after fitting consecutive cuts and yields the frozen M/104 bound. -/
theorem regularization_list_frozen_full_seven_of_split_triangle_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (cuts : Finset (PackedBoundary paths)) (cutCount : 31*cuts.card ≤ 16*p)
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (deleted : Finset (Fin p × Fin n))
    (covers : ∀ tri : SplitCyclicTriangle paths
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts) (·.fst),
      (tri.originalIncidences ∩ deleted).Nonempty)
    (cost : 5*deleted.card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  let pieces := packedPathPiece indexes cuts
  let parent (i : PackedBlockIndex cuts) := i.fst
  let dropped := liftOriginalIncidenceMask pieces parent deleted
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes (fun _ _ => rfl) cuts
  have mask := hitsSixStepRepeats_of_cover_split_cyclic_triangles contiguous simple (@unique) free deleted covers
  have size := liftOriginalIncidenceMask_card_le contiguous deleted
  have bound : (pieceIncidences pieces univ ∩ dropped).card ≤ (∑ i, (paths i).length)/5 := by
    apply (Finset.card_le_card Finset.inter_subset_right).trans
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    simpa only [Nat.mul_comm] using (Nat.mul_le_mul_left 5 size).trans cost
  exact regularization_list_frozen_full_seven_of_six_step_hit_mask paths simple (@unique) free hn hp dense long
    cuts cutCount width dropped mask bound

/-- The same incidence cover gives a distinct nonempty witness at the
starting averages for literal input paths. -/
theorem regularization_literal_frozen_full_seven_of_split_triangle_cover {n p : ℕ}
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
    (deleted : Finset (Fin p × Fin n))
    (covers : ∀ tri : SplitCyclicTriangle paths
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts) (·.fst),
      (tri.originalIncidences ∩ deleted).Nonempty)
    (cost : 5*deleted.card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_split_triangle_cover paths simple (@unique) free hn hp dense long
        cuts cutCount width deleted covers cost

end OnlineReachabilityPreservers
