import OnlineReachabilityPreservers.SynchronizedFullReturnErasure

/-! Use the arc and river tests for a supplied erasure at full cutoff seven. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Test the remaining comparisons after erasing chosen incidences.
The comparisons on which both pieces project stay fixed. -/
def FullSevenReturnErasureSafe {V I J : Type*} [DecidableEq V]
    (paths : I → List V) (pieces : J → List V) (parent : J → I) (deleted : Finset (J × V)) : Prop :=
  let kept := erasePieceIncidences pieces deleted
  NoCrossedParentReturnUpTo paths kept parent 1 ∧
    NoExtendedCrossedTwoStepReturn paths kept parent ∧ NoNestedCrossedTwoStepReturn paths kept parent

theorem fullBridgeFree_after_seven_return_erasure {V I J : Type*} [LinearOrder V] [LinearOrder I]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (J × V))
    (test : FullSevenReturnErasureSafe paths pieces parent deleted) :
    BridgeFree (Before (erasePieceIncidences pieces deleted)) 7 := by
  let kept := erasePieceIncidences pieces deleted
  obtain ⟨opposite, extended, nested⟩ := test
  have together {i j q : J} {x y : V} (same : parent i = parent j) (other : parent i ≠ parent q)
      (forward : Before paths (parent i) x y) (back : Before kept q y x)
      (left : x ∈ kept i) (right : y ∈ kept j) : i = j := by
    by_contra apart
    refine opposite (d := 1) (fun equal => apart equal.symm) same.symm le_rfl ![y,x] ![q]
      ?_ ?_ right left (same ▸ forward) ?_
    · intro a
      fin_cases a
      exact same ▸ other
    · intro a b _
      exact Subsingleton.elim a b
    · intro a
      fin_cases a
      exact back
  exact fullBridgeFree_of_extended_crossed_return_test parent
    (fun {i _ _} found => steps (listBefore_of_sublist (simple i) (erasePieceIncidences_sublist pieces deleted i) found))
    (fun {_ _ _} apart same first last =>
      disjoint apart same (mem_erasePieceIncidences.mp first).1 (mem_erasePieceIncidences.mp last).1)
    together extended nested free

/-- The two extension tests and the opposite-step test give the
original-average witness within both budgets and with mass at least M/104. -/
theorem regularization_list_frozen_full_seven_of_return_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤16*p)
    (width : ∀ j : PackedBlockIndex cuts, (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (deleted : Finset (PackedBlockIndex cuts × Fin n))
    (test : FullSevenReturnErasureSafe paths (packedPathPiece indexes cuts) (fun i => i.fst) deleted)
    (budget : (pieceIncidences (packedPathPiece indexes cuts) univ ∩ deleted).card≤(∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have vertexDense : 8*n≤M := (Nat.mul_le_mul_left 8 (le_max_left _ _)).trans (Nat.lt_of_not_ge low).le
  have step {i x y} (comparison : Before (packedPathPiece indexes cuts) i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : PackedBlockIndex cuts => paths j.fst)
      (simple i.fst) List.filter_sublist comparison
  have safe := fullBridgeFree_after_seven_return_erasure (fun i : PackedBlockIndex cuts => i.fst)
    (packedPathPiece_simple simple indexes cuts) (fun {_ _ _} => step)
    (fun {_ _ _} apart same left right => apart (packedPathPiece_disjoint indexes cuts same left right)) free deleted test
  exact regularization_list_frozen_full_of_repaired_packed_pieces paths simple hn hp vertexDense long
    indexes cuts cutCount width deleted safe budget

theorem regularization_literal_frozen_full_seven_of_return_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤16*p)
    (width : ∀ j : PackedBlockIndex cuts, (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (deleted : Finset (PackedBlockIndex cuts × Fin n))
    (test : FullSevenReturnErasureSafe paths (packedPathPiece indexes cuts) (fun i => i.fst) deleted)
    (budget : (pieceIncidences (packedPathPiece indexes cuts) univ ∩ deleted).card≤(∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_return_erasure paths simple free hn hp dense long
        indexes cuts cutCount width deleted test budget

end OnlineReachabilityPreservers
