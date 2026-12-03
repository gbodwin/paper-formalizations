import OnlineReachabilityPreservers.FullSevenExtensionPrefixBudget

/-! Choose each block's deletion length from the starts that it actually has. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

section Adaptive
variable {I J V : Type*} [DecidableEq J] [LinearOrder V] [Fintype J] [Fintype V]

/-- Occupied starts of actual crossed opposite comparisons. -/
noncomputable def crossedOppositeStarts (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Finset (J × V) := by
  classical
  exact univ.filter fun a =>
    a.2 ∈ pieces a.1 ∧ ∃ j q y, a.1 ≠ j ∧ parent a.1 = parent j ∧ parent a.1 ≠ parent q ∧
      y ∈ pieces j ∧ Before paths (parent a.1) y a.2 ∧ Before pieces q a.2 y

theorem mem_crossedOppositeStarts {paths : I → List V} {pieces : J → List V}
    {parent : J → I} {i : J} {x : V} :
    (i,x) ∈ crossedOppositeStarts paths pieces parent ↔
      x ∈ pieces i ∧ ∃ j q y, i ≠ j ∧ parent i = parent j ∧ parent i ≠ parent q ∧
        y ∈ pieces j ∧ Before paths (parent i) y x ∧ Before pieces q x y := by
  simp only [crossedOppositeStarts,mem_filter,mem_univ,true_and]

/-- Delete through the latest opposite start and up to the latest
extendible two-step start in this piece. -/
noncomputable def jointExtensionPrefixLength (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (j : J) : ℕ :=
  max (((crossedOppositeStarts paths pieces parent).filter (fun a => a.1 = j)).sup
        (fun a => (pieces j).idxOf a.2 + 1))
      (extensionPrefixLength pieces ((extendibleCrossingPairs paths pieces parent).image Prod.fst) j)

theorem jointExtensionPrefixLength_le (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (j : J) :
    jointExtensionPrefixLength paths pieces parent j ≤ (pieces j).length := by
  apply max_le
  · apply Finset.sup_le
    rintro ⟨i,x⟩ hx
    obtain ⟨start,same⟩ := mem_filter.mp hx
    change i = j at same
    subst i
    exact List.idxOf_lt_length_of_mem (mem_crossedOppositeStarts.mp start).1
  · exact extensionPrefixLength_le _ _ _

/-- This is the least prefix length that includes every opposite start
and the predecessors of every extendible two-step start of the piece. -/
theorem jointExtensionPrefixLength_le_iff (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (j : J) (b : ℕ) :
    jointExtensionPrefixLength paths pieces parent j ≤ b ↔
      (∀ x, (j,x) ∈ crossedOppositeStarts paths pieces parent → (pieces j).idxOf x < b) ∧
      (∀ x, (j,x) ∈ (extendibleCrossingPairs paths pieces parent).image Prod.fst → (pieces j).idxOf x ≤ b) := by
  let opposite := crossedOppositeStarts paths pieces parent
  let starts := (extendibleCrossingPairs paths pieces parent).image Prod.fst
  have onPiece {x : V} (start : (j,x) ∈ starts) : x ∈ pieces j := by
    obtain ⟨⟨⟨i,v⟩,⟨k,y⟩⟩,pair,same⟩ := mem_image.mp start
    have first : (i,v) = (j,x) := same
    cases first
    simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and] at pair
    obtain ⟨_,_,_,⟨u,before⟩,_,_⟩ := pair
    exact before.2.1
  constructor
  · intro bound
    obtain ⟨left,right⟩ := max_le_iff.mp bound
    constructor
    · intro x start
      have member : (j,x) ∈ opposite.filter (fun a => a.1 = j) := mem_filter.mpr ⟨start,rfl⟩
      exact (Finset.le_sup (f := fun a => (pieces j).idxOf a.2 + 1) member).trans left
    · intro x start
      have member : (j,x) ∈ starts.filter (fun a => a.1 = j ∧ a.2 ∈ pieces j) :=
        mem_filter.mpr ⟨start,rfl,onPiece start⟩
      exact (Finset.le_sup (f := fun a => (pieces j).idxOf a.2) member).trans right
  · rintro ⟨left,right⟩
    apply max_le
    · apply Finset.sup_le
      rintro ⟨i,x⟩ hx
      obtain ⟨start,same⟩ := mem_filter.mp hx
      change i = j at same
      subst i
      exact left x start
    · apply Finset.sup_le
      rintro ⟨i,x⟩ hx
      obtain ⟨start,same,_⟩ := mem_filter.mp hx
      change i = j at same
      subst i
      exact right x start

/-- Apply the smallest sufficient prefix length in each piece. -/
noncomputable def jointExtensionPrefixDeletions (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Finset (J × V) :=
  univ.biUnion (fun j => ((pieces j).take (jointExtensionPrefixLength paths pieces parent j)).toFinset.image (j, ·))

theorem mem_jointExtensionPrefixDeletions {paths : I → List V} {pieces : J → List V}
    {parent : J → I} {j : J} {v : V} :
    (j,v) ∈ jointExtensionPrefixDeletions paths pieces parent ↔
      v ∈ pieces j ∧ (pieces j).idxOf v < jointExtensionPrefixLength paths pieces parent j := by
  simp only [jointExtensionPrefixDeletions,mem_biUnion,mem_univ,true_and,mem_image,
    List.mem_toFinset,Prod.mk.injEq]
  constructor
  · rintro ⟨i,w,within,rfl,rfl⟩
    have on := List.mem_of_mem_take within
    exact ⟨on,(List.mem_take_iff_idxOf_lt on).mp within⟩
  · rintro ⟨on,within⟩
    exact ⟨j,v,(List.mem_take_iff_idxOf_lt on).mpr within,rfl,rfl⟩

/-- There are no duplicate charges between pieces, and a simple piece
contributes exactly its chosen prefix length. -/
theorem jointExtensionPrefixDeletions_card_eq (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (simple : ∀ j, (pieces j).Nodup) :
    (jointExtensionPrefixDeletions paths pieces parent).card =
      ∑ j, jointExtensionPrefixLength paths pieces parent j := by
  unfold jointExtensionPrefixDeletions
  rw [card_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup (simple j)),
      List.length_take,min_eq_left (jointExtensionPrefixLength_le paths pieces parent j)]
  · intro i _ j _ apart
    refine disjoint_left.mpr ?_
    intro w hi hj
    obtain ⟨_,_,first⟩ := mem_image.mp hi
    obtain ⟨_,_,last⟩ := mem_image.mp hj
    exact apart ((congrArg Prod.fst first).trans (congrArg Prod.fst last).symm)

/-- The selected prefix simultaneously handles opposite starts and
extendible two-step starts whenever the pieces of each parent are separated. -/
theorem fullSevenReturnErasureSafe_of_joint_adaptive_prefix
    (paths : I → List V) (pieces : J → List V) (parent : J → I)
    (simple : ∀ j, (pieces j).Nodup)
    (steps : ∀ ⦃i x y⦄, Before pieces i x y → Before paths (parent i) x y)
    (separated : ∀ ⦃i j⦄, i ≠ j → parent i = parent j →
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) x y) ∨
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) y x)) :
    FullSevenReturnErasureSafe paths pieces parent (jointExtensionPrefixDeletions paths pieces parent) := by
  let pairs := extendibleCrossingPairs paths pieces parent
  let starts := pairs.image Prod.fst
  let deleted := jointExtensionPrefixDeletions paths pieces parent
  have lengths (j : J) := (jointExtensionPrefixLength_le_iff paths pieces parent j
    (jointExtensionPrefixLength paths pieces parent j)).mp le_rfl
  have cover : CrossedTwoStepExtensionCover paths pieces parent starts ∅ := by
    intro i j a c x y z apart same aOther cOther distinct _ _ back first last extendLeft extendRight
    refine Or.inl (mem_image.mpr ⟨((i,x),(j,y)),?_,rfl⟩)
    simp only [pairs,extendibleCrossingPairs,mem_filter,mem_univ,true_and]
    exact ⟨apart,same,back,extendLeft,extendRight,a,c,z,aOther,cOther,distinct,first,last⟩
  refine fullSevenReturnErasureSafe_of_joint_extension_cover (paths := paths)
    parent simple (fun {_ _ _} h => steps h) (fun {_ _} h eq => separated h eq) starts ∅ cover deleted ?_ ?_
  · rintro ⟨i,u⟩ marked
    obtain ⟨x,nominate,before⟩ := (mem_crossedExtensionDeletions.mp marked).resolve_right
      (fun ⟨_,impossible,_⟩ => notMem_empty _ impossible)
    exact mem_jointExtensionPrefixDeletions.mpr ⟨before.1,before.2.2.trans_le ((lengths i).2 x nominate)⟩
  · intro i j d apart same small v a other _ first last back along
    have casesD : d = 0 ∨ d = 1 := by omega
    rcases casesD with rfl | rfl
    · exact listBefore_ne back (congrArg v (Fin.ext rfl))
    · have onX := mem_erasePieceIncidences.mp first
      have onY := mem_erasePieceIncidences.mp last
      have edge : Before pieces (a 0) (v 0) (v 1) :=
        listBefore_of_sublist (simple (a 0)) (erasePieceIncidences_sublist pieces deleted _) (along 0)
      have start : (i,v 0) ∈ crossedOppositeStarts paths pieces parent :=
        mem_crossedOppositeStarts.mpr ⟨onX.1,j,a 0,v 1,apart,same,other 0,onY.1,back,edge⟩
      exact onX.2 (mem_jointExtensionPrefixDeletions.mpr ⟨onX.1,(lengths i).1 (v 0) start⟩)

end Adaptive

/-- For the standard consecutive pieces, the sum of the per-piece
prefix lengths pays the original one-third erasure budget. -/
theorem regularization_list_frozen_full_seven_of_contiguous_adaptive_prefix {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (budget : let M := ∑ i, (paths i).length
      let L := 4*M/p
      (∑ j, jointExtensionPrefixLength paths (splitListPaths paths L) Sigma.fst j) ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_contiguous_erasure paths simple free hn hp dense long ?_
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  let J := ListBlockIndex paths L
  let pieces := splitListPaths paths L
  let deleted := jointExtensionPrefixDeletions paths pieces Sigma.fst
  have pieceSimple (j : J) : (pieces j).Nodup := List.filter_sublist.nodup (simple j.fst)
  have steps {i x y} (step : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : J => paths j.fst) (simple i.fst) List.filter_sublist step
  have safe := fullSevenReturnErasureSafe_of_joint_adaptive_prefix paths pieces Sigma.fst pieceSimple
    (fun {_ _ _} h => steps h)
    (fun {_ _} apart same => (listBlocks_ordered paths L apart same).imp id
      (fun backward {_ _} x y => backward y x))
  have repaired := fullBridgeFree_after_seven_return_erasure (fun i : J => i.fst)
    pieceSimple (fun {_ _ _} h => steps h) (fun {_ _ _} => splitListPaths_disjoint) free deleted safe
  have charge : deleted.card ≤ M/3 :=
    (jointExtensionPrefixDeletions_card_eq paths pieces Sigma.fst pieceSimple).le.trans budget
  exact ⟨deleted,repaired,(card_le_card inter_subset_right).trans charge⟩

/-- The adaptive prefix bound also works for the literal distinct-path
convention when the original rows are distinct and nonempty. -/
theorem regularization_literal_frozen_full_seven_of_contiguous_adaptive_prefix {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (budget : let M := ∑ i, (paths i).length
      let L := 4*M/p
      (∑ j, jointExtensionPrefixLength paths (splitListPaths paths L) Sigma.fst j) ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_contiguous_adaptive_prefix paths simple free hn hp dense long budget

end OnlineReachabilityPreservers
