import OnlineReachabilityPreservers.FullSevenExtensionCharge
import OnlineReachabilityPreservers.FrozenFullSixConflicts

/-! Repair crossed opposite comparisons first and charge only the residual extensions. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

section
variable {I J V : Type*} [DecidableEq J] [LinearOrder V]

omit [DecidableEq J] in
/-- The same-vertex cover used to repair opposite cuts rules out every
crossed return of length one after erasure. -/
theorem noCrossedParentReturnUpTo_one_of_opposite_cut_cover
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (simple : ∀ j, (pieces j).Nodup) (deleted : Finset (J × V))
    (cover : ∀ ⦃a b⦄, CrossedOppositeConflict paths pieces parent a b → a ∈ deleted ∨ b ∈ deleted) :
    NoCrossedParentReturnUpTo paths (erasePieceIncidences pieces deleted) parent 1 := by
  intro i j d apart same small v arcs other _ first last back between
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · exact listBefore_ne back (congrArg v (Fin.ext rfl))
  · have start := mem_erasePieceIncidences.mp first
    have finish := mem_erasePieceIncidences.mp last
    have support := mem_erasePieceIncidences.mp (between 0).1
    have edge : CrossedOppositeConflict paths pieces parent (i,v 0) (arcs 0,v 0) :=
      ⟨rfl,j,v 1,apart.symm,same.symm,other 0,finish.1,start.1,back,
        listBefore_of_sublist (simple (arcs 0)) (erasePieceIncidences_sublist _ _ _) (between 0)⟩
    exact (cover edge).elim start.2 support.2

/-- Erasing two sets in sequence is erasing their union. -/
theorem erasePieceIncidences_union (pieces : J → List V) (first second : Finset (J × V)) :
    erasePieceIncidences (erasePieceIncidences pieces first) second =
      erasePieceIncidences pieces (first ∪ second) := by
  classical
  funext j
  simp [erasePieceIncidences,List.filter_filter,Bool.and_comm]

/-- The second-stage extension marks are live after the first stage.
The exact charge counts only occupied incidences of the first mask. -/
theorem sequentialExtensionErasure_cost [Fintype J] [Fintype V]
    (pieces : J → List V) (first starts ends : Finset (J × V)) :
    let extra := crossedExtensionDeletions (erasePieceIncidences pieces first) starts ends
    (pieceIncidences pieces univ ∩ (first ∪ extra)).card =
      (pieceIncidences pieces univ ∩ first).card + extra.card := by
  let extra := crossedExtensionDeletions (erasePieceIncidences pieces first) starts ends
  let occupied := pieceIncidences pieces univ
  have live {a : J × V} (on : a ∈ extra) : a ∈ occupied ∧ a ∉ first := by
    obtain ⟨i,v⟩ := a
    have present : v ∈ erasePieceIncidences pieces first i := by
      rcases mem_crossedExtensionDeletions.mp on with ⟨_,_,step⟩ | ⟨_,_,step⟩
      · exact step.1
      · exact step.2.1
    obtain ⟨before,unmarked⟩ := mem_erasePieceIncidences.mp present
    exact ⟨mem_pieceIncidences.mpr ⟨mem_univ _,before⟩,unmarked⟩
  have partition : occupied ∩ (first ∪ extra) = (occupied ∩ first) ∪ extra := by
    ext a
    simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨on,marked | second⟩
      · exact Or.inl ⟨on,marked⟩
      · exact Or.inr second
    · rintro (⟨on,marked⟩ | second)
      · exact ⟨on,Or.inl marked⟩
      · exact ⟨(live second).1,Or.inr second⟩
  change (occupied ∩ (first ∪ extra)).card = (occupied ∩ first).card + extra.card
  rw [partition,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h second => (live second).2 (mem_inter.mp h).2

end

/-- Choose the cheaper residual extension side in each original row
after repairing crossed opposite comparisons. -/
theorem regularization_list_frozen_full_seven_of_sequential_opposite_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (budget : let M := ∑ i, (paths i).length
      let pieces := splitListPaths paths (4*M/p)
      ∃ first : Finset (_ × Fin n),
        (∀ ⦃a b⦄, CrossedOppositeConflict paths pieces Sigma.fst a b → a ∈ first ∨ b ∈ first) ∧
        (pieceIncidences pieces univ ∩ first).card +
          groupedExtensionCharge paths (erasePieceIncidences pieces first) Sigma.fst Sigma.fst ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_contiguous_erasure paths simple free hn hp dense long ?_
  let L := 4*(∑ i, (paths i).length)/p
  let J := ListBlockIndex paths L
  let pieces := splitListPaths paths L
  let parent (i : J) := i.fst
  obtain ⟨first,covers,paid⟩ := budget
  let remaining := erasePieceIncidences pieces first
  have simplePieces (i : J) : (pieces i).Nodup := List.filter_sublist.nodup (simple i.fst)
  have simpleRemaining (i : J) : (remaining i).Nodup :=
    (erasePieceIncidences_sublist pieces first i).nodup (simplePieces i)
  have remainingSteps {i x y} (step : Before remaining i x y) : Before paths (parent i) x y :=
    splitPath_step simple (listBefore_of_sublist (simplePieces i) (erasePieceIncidences_sublist _ _ _) step)
  have containing {i x} (on : x ∈ remaining i) : x ∈ pieces i :=
    (mem_erasePieceIncidences.mp on).1
  have remainingApart {i j x} (apart : i ≠ j) (same : parent i = parent j)
      (left : x ∈ remaining i) (right : x ∈ remaining j) : False :=
    splitListPaths_disjoint apart same (containing left) (containing right)
  have remainingOrder {i j : J} (apart : i ≠ j) (same : parent i = parent j) :
      (∀ ⦃x y⦄, x ∈ remaining i → y ∈ remaining j → Before paths (parent i) x y) ∨
      (∀ ⦃x y⦄, x ∈ remaining i → y ∈ remaining j → Before paths (parent i) y x) :=
    (listBlocks_ordered paths L apart same).imp
      (fun h {_ _} left right => h (containing left) (containing right))
      (fun h {_ _} left right => h (containing right) (containing left))
  have opposite : NoCrossedParentReturnUpTo paths remaining parent 1 :=
    noCrossedParentReturnUpTo_one_of_opposite_cut_cover simplePieces first (fun {_ _} h => covers h)
  obtain ⟨starts,ends,extensionCover,extensionCost⟩ :=
    exists_crossedTwoStepExtensionCover_of_grouped_charge paths remaining parent simpleRemaining parent (by
      intro e on
      simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and] at on
      exact on.2.1)
  let extra := crossedExtensionDeletions remaining starts ends
  have safe := fullSevenReturnErasureSafe_of_extension_cover parent simpleRemaining
    (fun {_ _ _} => remainingSteps) opposite (fun {_ _} => remainingOrder) _ _ extensionCover
  have repaired := fullBridgeFree_after_seven_return_erasure parent simpleRemaining (fun {_ _ _} => remainingSteps)
    (fun {_ _ _} => remainingApart) free extra safe
  refine ⟨first ∪ extra,?_,?_⟩
  · exact erasePieceIncidences_union pieces first extra ▸ repaired
  · rw [sequentialExtensionErasure_cost pieces first starts ends,extensionCost]
    exact paid

/-- The sequential opposite and extension repair also gives a distinct
nonempty witness in the literal model. -/
theorem regularization_literal_frozen_full_seven_of_sequential_opposite_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i ≠ [])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (budget : let M := ∑ i, (paths i).length
      let pieces := splitListPaths paths (4*M/p)
      ∃ first : Finset (_ × Fin n),
        (∀ ⦃a b⦄, CrossedOppositeConflict paths pieces Sigma.fst a b → a ∈ first ∨ b ∈ first) ∧
        (pieceIncidences pieces univ ∩ first).card +
          groupedExtensionCharge paths (erasePieceIncidences pieces first) Sigma.fst Sigma.fst ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_sequential_opposite_cover paths simple free hn hp dense long budget

end OnlineReachabilityPreservers
