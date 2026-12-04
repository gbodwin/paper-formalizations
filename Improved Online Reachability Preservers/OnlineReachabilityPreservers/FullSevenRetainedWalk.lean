import OnlineReachabilityPreservers.FrozenHalfFourConflicts
import OnlineReachabilityPreservers.FullContiguousWalkNormalForms

/-! Test a specified consecutive partition at full cutoff seven. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] {paths : I → List V}

/-- Through full cutoff seven any bridge created by disjoint consecutive
pieces has size exactly seven and its whole chain avoids its river parent. -/
theorem Bridge.fullSeven_parent_exclusion {J : Type*} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) {d : ℕ} (short : d+2 ≤ 7)
    (bridge : Bridge (Before pieces) d) :
    d = 5 ∧ ∀ a, parent (bridge.arc a) ≠ parent bridge.river := by
  obtain ⟨x, y, l, lengthBound, comparison, ⟨walk⟩, excluded⟩ :=
    bridge.exists_short_otherRowWalk_and_parent_exclusion contiguous simple
  have freeSix : BridgeFree (Before paths) 6 := fun n small => free (by omega)
  have noShort := noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) freeSix le_rfl
  have atLeastSix : 6 ≤ l := by
    by_contra! shorter
    exact (noShort (by omega) comparison).false walk
  exact ⟨by omega, excluded (by omega)⟩

section RetainedWalk

variable {J : Type*}

/-- All comparisons in the seven-piece bridge survive one specified
partition. The comparison walk is recorded on the original rows. -/
def HasRetainedSixStepRepeat (paths : I → List V) (pieces : J → List V) (parent : J → I) : Prop :=
  ∃ (river : J) (arc : Fin 6 ↪ J) (x y : V) (walk : OtherRowWalk paths (parent river) x y 6),
    (∃ a ≤ 2, walk.row a = walk.row (a+3)) ∧ Before pieces river x y ∧
    ∀ a : Fin 6, parent (arc a) = walk.row a.val ∧
      Before pieces (arc a) (walk.vertex a.val) (walk.vertex (a.val+1))

private theorem DisjointContiguousPieces.simple_of_simple_source
    {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    (j : J) : (pieces j).Nodup := by
  obtain ⟨lo, hi, interval⟩ := contiguous.1 j
  rw [interval]
  exact List.filter_sublist.nodup (simple (parent j))

private theorem competingWalk_six_is_shortest
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    {i x y} (comparison : Before paths i x y)
    {l} (walk : OtherRowWalk paths i x y l) : 6 ≤ l := by
  by_contra! short
  have freeSix : BridgeFree (Before paths) 6 := fun n small => free (by omega)
  exact ((noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) freeSix le_rfl)
    (by omega) comparison).false walk

/-- An incidence deletion on a chosen consecutive partition
preserves full cutoff seven exactly when it breaks every retained
six-step repeat. -/
theorem fullSeven_contiguous_subpieces_iff_no_retained_six_step_repeat
    {pieces retained : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ j, (retained j).Sublist (pieces j))
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) :
    BridgeFree (Before retained) 7 ↔ ¬ HasRetainedSixStepRepeat paths retained parent := by
  have includeComparison {j x y} (step : Before retained j x y) : Before pieces j x y :=
    listBefore_of_sublist (contiguous.simple_of_simple_source simple j) (sub j) step
  have projected {j x y} (step : Before retained j x y) : Before paths (parent j) x y :=
    contiguous.project simple (includeComparison step)
  constructor
  · rintro safe ⟨river, arc, x, y, walk, _, riverStep, kept⟩
    have comparison := projected riverStep
    have distinct := (shortest_otherRowWalk walk
      (fun w => competingWalk_six_is_shortest (@unique) free comparison w)).1
    have bridge : Bridge (Before retained) 5 := {
      vertex := fun j => walk.vertex j.val
      arc := arc
      river := river
      distinctVertices := by
        intro a b eq
        by_contra ne
        rcases lt_or_gt_of_ne ne with ab | ba
        · exact distinct a.val b.val ab (by omega) eq
        · exact distinct b.val a.val ba (by omega) eq.symm
      distinctArcs := arc.injective
      river_ne_arc := by
        intro i eq
        have other := (walk.step i.val i.isLt).1
        rw [← (kept i).1, ← eq] at other
        exact other rfl
      riverStep := by simpa only [Fin.val_zero, Fin.val_last, walk.first, walk.last] using riverStep
      arcStep := fun a => (kept a).2
    }
    exact (safe (by decide : 5+2 ≤ 7)).false bridge
  · intro safe d small
    refine ⟨fun bridge => ?_⟩
    let lifted : Bridge (Before pieces) d :=
      bridge.mapPaths id Function.injective_id (fun _ _ _ step => includeComparison step)
    obtain ⟨length, avoidsRiver⟩ := lifted.fullSeven_parent_exclusion contiguous simple (@unique) free small
    change ∀ a, parent (bridge.arc a) ≠ parent bridge.river at avoidsRiver
    subst d
    let vertex (n : ℕ) := bridge.vertex ⟨min n 6, by omega⟩
    let row (n : ℕ) := parent (bridge.arc ⟨min n 5, by omega⟩)
    have vertexAt (j : Fin 7) : vertex j.val = bridge.vertex j := by
      have bound : j.val ≤ 6 := by omega
      simp [vertex, Nat.min_eq_left bound, Fin.eta]
    have rowAt (j : Fin 6) : row j.val = parent (bridge.arc j) := by
      have bound : j.val ≤ 5 := by omega
      simp [row, Nat.min_eq_left bound, Fin.eta]
    have kept (j : Fin 6) : Before retained (bridge.arc j) (vertex j.val) (vertex (j.val+1)) := by
      rw [show vertex j.val = bridge.vertex j.castSucc from vertexAt j.castSucc,
        show vertex (j.val+1) = bridge.vertex j.succ from vertexAt j.succ]
      exact bridge.arcStep j
    let w : OtherRowWalk paths (parent bridge.river)
        (bridge.vertex 0) (bridge.vertex (Fin.last 6)) 6 :=
      ⟨vertex, row, vertexAt 0, vertexAt (Fin.last 6), fun q inRange => by
        let j : Fin 6 := ⟨q, inRange⟩
        change row j.val ≠ parent bridge.river ∧ Before paths (row j.val) (vertex j.val) (vertex (j.val+1))
        rw [rowAt]
        exact ⟨avoidsRiver j, projected (kept j)⟩⟩
    have comparison := projected bridge.riverStep
    have minimal {l} (candidate : OtherRowWalk paths (parent bridge.river)
        (bridge.vertex 0) (bridge.vertex (Fin.last 6)) l) : 6 ≤ l :=
      competingWalk_six_is_shortest (@unique) free comparison candidate
    obtain ⟨a, b, order, bound, sameRow⟩ :=
      shortest_otherRowWalk_exists_repeat w (fun p => minimal p) free comparison (by decide)
    obtain ⟨_, gap, position⟩ :=
      shortest_otherRowWalk_repeat_shape_seven w (fun p => minimal p)
        (@unique) free comparison (by decide) order bound sameRow
    exact safe ⟨bridge.river, ⟨bridge.arc, bridge.distinctArcs⟩, _, _, w,
      ⟨a, position, gap ▸ sameRow⟩, bridge.riverStep, fun j => ⟨(rowAt j).symm, kept j⟩⟩

/-- A chosen consecutive partition preserves full cutoff seven
exactly when it retains no six-step repeat. -/
theorem fullSeven_contiguous_pieces_iff_no_retained_six_step_repeat
    {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) :
    BridgeFree (Before pieces) 7 ↔ ¬ HasRetainedSixStepRepeat paths pieces parent :=
  fullSeven_contiguous_subpieces_iff_no_retained_six_step_repeat contiguous simple
    (fun _ => List.Sublist.refl _) (@unique) free

/-- A mask hits every retained six-step repeat if it deletes an
endpoint incidence of its river comparison or of one of its six arcs. -/
def HitsSixStepRepeats (paths : I → List V) (pieces : J → List V) (parent : J → I)
    (deleted : Finset (J × V)) : Prop :=
  ∀ (river : J) (arc : Fin 6 ↪ J) (x y : V) (walk : OtherRowWalk paths (parent river) x y 6),
    (∃ a ≤ 2, walk.row a = walk.row (a+3)) → Before pieces river x y →
    (∀ a : Fin 6, parent (arc a) = walk.row a.val ∧
      Before pieces (arc a) (walk.vertex a.val) (walk.vertex (a.val+1))) →
    (river, x) ∈ deleted ∨ (river, y) ∈ deleted ∨
      ∃ a : Fin 6, (arc a, walk.vertex a.val) ∈ deleted ∨ (arc a, walk.vertex (a.val+1)) ∈ deleted

private theorem before_erase_iff_surviving_endpoints {pieces : J → List V} {deleted : Finset (J × V)}
    {j : J} {x y : V} (simple : (pieces j).Nodup) :
    Before (erasePieceIncidences pieces deleted) j x y ↔
      Before pieces j x y ∧ (j, x) ∉ deleted ∧ (j, y) ∉ deleted := by
  constructor
  · intro step
    exact ⟨listBefore_of_sublist simple (erasePieceIncidences_sublist pieces deleted j) step,
      (mem_erasePieceIncidences.mp step.1).2, (mem_erasePieceIncidences.mp step.2.1).2⟩
  · rintro ⟨step, xKeep, yKeep⟩
    have xOn := mem_erasePieceIncidences.mpr ⟨step.1, xKeep⟩
    have yOn := mem_erasePieceIncidences.mpr ⟨step.2.1, yKeep⟩
    rcases listBefore_total xOn yOn (listBefore_ne step) with same | reverse
    · exact same
    · exact (lt_asymm step.2.2
        (listBefore_of_sublist simple (erasePieceIncidences_sublist pieces deleted j) reverse).2.2).elim

/-- Hitting those incidences is necessary and sufficient for the
erased pieces to exclude full bridges through seven. -/
theorem fullSeven_erase_contiguous_pieces_iff_hits_six_step_repeats
    {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (J × V)) :
    BridgeFree (Before (erasePieceIncidences pieces deleted)) 7 ↔
      HitsSixStepRepeats paths pieces parent deleted := by
  classical
  rw [fullSeven_contiguous_subpieces_iff_no_retained_six_step_repeat contiguous simple
    (erasePieceIncidences_sublist pieces deleted) (@unique) free]
  have test {j x y} : Before (erasePieceIncidences pieces deleted) j x y ↔
      Before pieces j x y ∧ (j, x) ∉ deleted ∧ (j, y) ∉ deleted :=
    before_erase_iff_surviving_endpoints (contiguous.simple_of_simple_source simple j)
  constructor
  · intro forbidden river arc x y walk same before preserved
    by_contra! none
    exact forbidden ⟨river, arc, x, y, walk, same, test.mpr ⟨before, none.1, none.2.1⟩,
      fun a => ⟨(preserved a).1, test.mpr ⟨(preserved a).2, none.2.2 a⟩⟩⟩
  · rintro hit ⟨river, arc, x, y, walk, same, before, preserved⟩
    obtain ⟨riverStep, xAlive, yAlive⟩ := test.mp before
    rcases hit river arc x y walk same riverStep (fun a => ⟨(preserved a).1, (test.mp (preserved a).2).1⟩)
      with xGone | yGone | ⟨a, sourceGone | targetGone⟩
    · exact xAlive xGone
    · exact yAlive yGone
    · exact (test.mp (preserved a).2).2.1 sourceGone
    · exact (test.mp (preserved a).2).2.2 targetGone

end RetainedWalk

end OnlineReachabilityPreservers
