import OnlineReachabilityPreservers.FullSevenSurvivorPacking
import OnlineReachabilityPreservers.SynchronizedFullCleaning

/-! Original-average caps with common corners allowed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The row-first construction keeps one eighth of the original mass
when each distinct-row triangle has a common corner. -/
theorem regularization_list_frozen_full_seven_of_common_corner {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7)
    (center : DirectedTrianglesHaveCommonCorner paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · exact regularization_list_frozen_low_mass paths simple free.halfFree (by omega) hn hp dense long low
  have high : 8*max n p≤M := (Nat.lt_of_not_ge low).le
  exact regularization_list_frozen_full_of_safe_synchronized_splits (a := 1) (b := 1) (retention := 8)
    paths simple free (by decide)
    (fun indexes => packedPathPiece_fullFree_seven_of_common_corner simple indexes free center)
    hn hp ((Nat.mul_le_mul_left 8 (le_max_left _ _)).trans high)
    ((Nat.mul_le_mul_left 8 (le_max_right _ _)).trans high) (by decide) (by decide) le_rfl (by simp)
    (by dsimp only; norm_num)

/-- Distinct nonempty input has a distinct nonempty witness with the
same one-eighth retention and original caps. -/
theorem regularization_literal_frozen_full_seven_of_common_corner {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7)
    (center : DirectedTrianglesHaveCommonCorner paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 8)
    paths distinct nonempty simple free (by omega) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_common_corner paths simple free center hn hp dense long

/-- It suffices to erase at most two sevenths of the original incidences
to leave only triangles with a common corner in the original input. The witness
keeps one 232nd of the original mass and all four original caps. -/
theorem regularization_list_frozen_full_seven_of_original_center_after_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (Fin p × Fin n))
    (center : OriginalCenter paths (erasePieceIncidences paths deleted))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (cost : 7*(pieceIncidences paths univ ∩ deleted).card≤2*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤232*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by omega) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,by omega,upper,caps⟩
  have room : 8*max n p≤M := (Nat.lt_of_not_ge low).le
  let kept := erasePieceIncidences paths deleted
  have sub (i : Fin p) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i : Fin p) := (sub i).nodup (simple i)
  have mass : (∑ i, (kept i).length)+(pieceIncidences paths univ ∩ deleted).card=M :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  unfold kept at mass
  obtain ⟨indexes⟩ := exists_packedPathRanks paths simple
    (fun _ short => free (short.trans (by decide)))
  have pos := (four_average_width hp long).1
  obtain ⟨cuts,bound,legal,width⟩ := survivor_packing simple sub free center indexes pos
  exact regularization_list_frozen_full_of_packed_blocks (a := 5) (b := 7) (retention := 232)
    (paths := paths) (cuts := cuts) (survivorPiece kept indexes cuts)
    (fun j => List.filter_sublist.nodup (keptSimple j.fst)) legal
    (survivorPiece_sum keptSimple sub indexes cuts) width bound
    hn hp ((Nat.mul_le_mul_left 8 (le_max_left _ _)).trans room)
    ((Nat.mul_le_mul_left 8 (le_max_right _ _)).trans room) (by decide) (by decide)
    (by omega) (by omega) (by dsimp only; norm_num)

/-- The same two-sevenths erasure condition gives a distinct nonempty
witness for literal input. -/
theorem regularization_literal_frozen_full_seven_of_original_center_after_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (Fin p × Fin n))
    (center : OriginalCenter paths (erasePieceIncidences paths deleted))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (cost : 7*(pieceIncidences paths univ ∩ deleted).card≤2*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤232*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 232)
    paths distinct nonempty simple free (by omega) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_original_center_after_erasure paths simple free deleted center hn hp dense long cost

end OnlineReachabilityPreservers
