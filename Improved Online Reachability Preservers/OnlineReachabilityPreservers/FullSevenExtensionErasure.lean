import OnlineReachabilityPreservers.FullSevenReturnErasure

/-! Cover extensions of crossed two-step returns by trimming around nominated endpoints. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

local instance decidableExtensionBefore {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

section

variable {I J V : Type*} [LinearOrder V]

/-- Every crossed two-step return that can extend at both ends has a nominated endpoint.
A start nomination forbids predecessors in its piece. An end nomination
forbids successors in its piece. -/
def CrossedTwoStepExtensionCover [DecidableEq J]
    (paths : I → List V) (pieces : J → List V) (parent : J → I)
    (starts ends : Finset (J × V)) : Prop :=
  ∀ ⦃i j a c : J⦄ ⦃x y z : V⦄, i ≠ j → parent i = parent j →
    parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
    x ∈ pieces i → y ∈ pieces j → Before paths (parent i) y x →
    Before pieces a x z → Before pieces c z y →
    (∃ u, Before pieces i u x) → (∃ w, Before pieces j y w) →
    (i,x) ∈ starts ∨ (j,y) ∈ ends

variable [DecidableEq J]

private def extensionPredecessors (pieces : J → List V) (jv : J × V) : Finset (J × V) :=
  ((pieces jv.1).toFinset.filter (fun v => Before pieces jv.1 v jv.2)).image (jv.1, ·)

private def extensionSuccessors (pieces : J → List V) (jv : J × V) : Finset (J × V) :=
  ((pieces jv.1).toFinset.filter (fun v => Before pieces jv.1 jv.2 v)).image (jv.1, ·)

/-- Mark every predecessor of a nominated start and every successor of a
nominated end, in the corresponding piece. -/
def crossedExtensionDeletions (pieces : J → List V) (starts ends : Finset (J × V)) :
    Finset (J × V) :=
  starts.biUnion (extensionPredecessors pieces) ∪ ends.biUnion (extensionSuccessors pieces)

theorem mem_crossedExtensionDeletions {pieces : J → List V} {starts ends : Finset (J × V)}
    {j : J} {v : V} :
    (j,v) ∈ crossedExtensionDeletions pieces starts ends ↔
      (∃ x, (j,x) ∈ starts ∧ Before pieces j v x) ∨
      (∃ y, (j,y) ∈ ends ∧ Before pieces j y v) := by
  simp only [crossedExtensionDeletions,mem_union,mem_biUnion,extensionPredecessors,extensionSuccessors,
    mem_image,mem_filter,List.mem_toFinset,Prod.mk.injEq]
  constructor
  · rintro (⟨⟨i,x⟩, nominated,w,⟨_,step⟩,rfl,rfl⟩ |
      ⟨⟨i,y⟩, nominated,w,⟨_,step⟩,rfl,rfl⟩)
    · exact Or.inl ⟨x,nominated,step⟩
    · exact Or.inr ⟨y,nominated,step⟩
  · rintro (⟨x,nominated,step⟩ | ⟨y,nominated,step⟩)
    · exact Or.inl ⟨(j,x),nominated,v,⟨step.1,step⟩,rfl,rfl⟩
    · exact Or.inr ⟨(j,y),nominated,v,⟨step.2.1,step⟩,rfl,rfl⟩

private theorem card_extensionPredecessors_le (pieces : J → List V) (jv : J × V) :
    (extensionPredecessors pieces jv).card ≤ (pieces jv.1).idxOf jv.2 := by
  let row := pieces jv.1
  have inside : row.toFinset.filter (fun v => Before pieces jv.1 v jv.2) ⊆
      (row.take (row.idxOf jv.2)).toFinset := by
    intro v hv
    have step := (mem_filter.mp hv).2
    exact List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt step.1).mpr step.2.2)
  exact card_image_le.trans ((card_le_card inside).trans
    ((List.toFinset_card_le _).trans (List.length_take.trans_le (min_le_left _ _))))

private theorem card_extensionSuccessors_le (pieces : J → List V) (jv : J × V) :
    (extensionSuccessors pieces jv).card ≤
      (pieces jv.1).length - ((pieces jv.1).idxOf jv.2 + 1) := by
  let row := pieces jv.1
  let first := row.idxOf jv.2 + 1
  have inside : row.toFinset.filter (fun v => Before pieces jv.1 jv.2 v) ⊆
      (row.drop first).toFinset := by
    intro v hv
    have step := (mem_filter.mp hv).2
    have order : first ≤ row.idxOf v := step.2.2
    have fits : row.idxOf v < row.length := List.idxOf_lt_length_of_mem step.2.1
    have sum : first + (row.idxOf v - first) = row.idxOf v := Nat.add_sub_of_le order
    apply List.mem_toFinset.mpr
    apply List.mem_drop_iff_getElem.mpr
    refine ⟨row.idxOf v - first, by omega, ?_⟩
    simp only [sum, List.getElem_idxOf fits]
  exact card_image_le.trans ((card_le_card inside).trans
    ((List.toFinset_card_le _).trans_eq List.length_drop))

/-- The actual union charge is bounded by the sum of the individual
prefix and suffix lengths. Shared deletions cost only once. -/
theorem crossedExtensionDeletions_card_le (pieces : J → List V) (starts ends : Finset (J × V)) :
    (crossedExtensionDeletions pieces starts ends).card ≤
      (∑ jv ∈ starts, (pieces jv.1).idxOf jv.2) +
        ∑ jv ∈ ends, ((pieces jv.1).length - ((pieces jv.1).idxOf jv.2 + 1)) :=
  (card_union_le _ _).trans (Nat.add_le_add
    (card_biUnion_le.trans (sum_le_sum fun jv _ => card_extensionPredecessors_le pieces jv))
    (card_biUnion_le.trans (sum_le_sum fun jv _ => card_extensionSuccessors_le pieces jv)))

/-- Count each ordered pair of return endpoints once, irrespective
of how many detours witness the same extendible crossed return. -/
noncomputable def extendibleCrossingPairs [Fintype J] [Fintype V] (paths : I → List V)
    (pieces : J → List V) (parent : J → I) : Finset ((J × V) × (J × V)) := by
  let crossing (e : (J × V) × (J × V)) :=
    e.1.1 ≠ e.2.1 ∧ parent e.1.1 = parent e.2.1 ∧
      Before paths (parent e.1.1) e.2.2 e.1.2 ∧
      (∃ u, Before pieces e.1.1 u e.1.2) ∧ (∃ w, Before pieces e.2.1 e.2.2 w) ∧
      ∃ a c z, parent e.1.1 ≠ parent a ∧ parent e.1.1 ≠ parent c ∧ parent a ≠ parent c ∧
        Before pieces a e.1.2 z ∧ Before pieces c z e.2.2
  exact @Finset.filter _ crossing (Classical.decPred _) univ

/-- Independently choose the cheaper end of each extendible crossed return.
The bound counts a pair only once and the actual deletion set shares overlaps. -/
theorem exists_crossedTwoStepExtensionCover_of_pair_charge [Fintype J] [Fintype V]
    (paths : I → List V) (pieces : J → List V) (parent : J → I) :
    ∃ starts ends : Finset (J × V), CrossedTwoStepExtensionCover paths pieces parent starts ends ∧
      (crossedExtensionDeletions pieces starts ends).card ≤
        ∑ e ∈ extendibleCrossingPairs paths pieces parent,
          min ((pieces e.1.1).idxOf e.1.2) ((pieces e.2.1).length - ((pieces e.2.1).idxOf e.2.2 + 1)) := by
  let pairs := extendibleCrossingPairs paths pieces parent
  let left (e : (J × V) × (J × V)) := (pieces e.1.1).idxOf e.1.2
  let right (e : (J × V) × (J × V)) := (pieces e.2.1).length - ((pieces e.2.1).idxOf e.2.2 + 1)
  let starts := (pairs.filter fun e => left e ≤ right e).image Prod.fst
  let ends := (pairs.filter fun e => right e < left e).image Prod.snd
  refine ⟨starts,ends,?_,?_⟩
  · intro i j a c x y z apart same aOther cOther distinct _ _ reverse first last extendLeft extendRight
    let e := ((i,x),(j,y))
    have pair : e ∈ pairs := by
      simp only [pairs,extendibleCrossingPairs,mem_filter,mem_univ,true_and]
      exact ⟨apart,same,reverse,extendLeft,extendRight,
        a,c,z,aOther,cOther,distinct,first,last⟩
    rcases le_or_gt (left e) (right e) with start | last
    · exact Or.inl (mem_image.mpr ⟨e,mem_filter.mpr ⟨pair,start⟩,rfl⟩)
    · exact Or.inr (mem_image.mpr ⟨e,mem_filter.mpr ⟨pair,last⟩,rfl⟩)
  · let chosen (e : (J × V) × (J × V)) :=
      if left e ≤ right e then extensionPredecessors pieces e.1 else extensionSuccessors pieces e.2
    have contained : crossedExtensionDeletions pieces starts ends ⊆ pairs.biUnion chosen := by
      intro jv marked
      rcases mem_union.mp marked with h | h
      · obtain ⟨x,xIn,atX⟩ := mem_biUnion.mp h
        obtain ⟨e,eIn,rfl⟩ := mem_image.mp xIn
        exact mem_biUnion.mpr ⟨e,(mem_filter.mp eIn).1,
          by simpa only [chosen,ite_eq_left (mem_filter.mp eIn).2]⟩
      · obtain ⟨y,yIn,atY⟩ := mem_biUnion.mp h
        obtain ⟨e,eIn,rfl⟩ := mem_image.mp yIn
        exact mem_biUnion.mpr ⟨e,(mem_filter.mp eIn).1,
          by simpa only [chosen,ite_eq_right (Nat.not_le.mpr (mem_filter.mp eIn).2)]⟩
    refine (card_le_card contained).trans (card_biUnion_le.trans (sum_le_sum fun e _ => ?_))
    change (chosen e).card ≤ min (left e) (right e)
    by_cases cheaper : left e ≤ right e
    · simpa only [chosen,ite_eq_left cheaper,min_eq_left cheaper] using card_extensionPredecessors_le pieces e.1
    · simpa only [chosen,ite_eq_right cheaper,min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge cheaper))]
        using card_extensionSuccessors_le pieces e.2

/-- If retained nominated starts have no predecessors and retained
nominated ends have no successors, every marked incidence must be erased
when its nominating endpoint is retained. -/
theorem crossedExtensionDeletions_subset_of_keeps_nominations
    (pieces : J → List V) (starts ends deleted : Finset (J × V))
    (simple : ∀ j, (pieces j).Nodup)
    (keepsStarts : Disjoint starts deleted) (keepsEnds : Disjoint ends deleted)
    (startFirst : ∀ ⦃j x v⦄, (j,x) ∈ starts → ¬ Before (erasePieceIncidences pieces deleted) j v x)
    (endLast : ∀ ⦃j y v⦄, (j,y) ∈ ends → ¬ Before (erasePieceIncidences pieces deleted) j y v) :
    crossedExtensionDeletions pieces starts ends ⊆ deleted := by
  rintro ⟨j,v⟩ marked
  by_contra kept
  have sub := erasePieceIncidences_sublist pieces deleted j
  rcases mem_crossedExtensionDeletions.mp marked with ⟨x,start,step⟩ | ⟨y,last,step⟩
  · apply startFirst start
    refine (listBefore_sublist_iff (simple j) sub (mem_erasePieceIncidences.mpr ⟨step.1,kept⟩)
      (mem_erasePieceIncidences.mpr ⟨step.2.1,fun hit => disjoint_left.mp keepsStarts start hit⟩)).mpr step
  · apply endLast last
    refine (listBefore_sublist_iff (simple j) sub
      (mem_erasePieceIncidences.mpr ⟨step.1,fun hit => disjoint_left.mp keepsEnds last hit⟩)
      (mem_erasePieceIncidences.mpr ⟨step.2.1,kept⟩)).mpr step

/-- A mask containing the marked extensions can also delete incidences
to remove crossed opposite comparisons. Separation excludes nesting. -/
theorem fullSevenReturnErasureSafe_of_joint_extension_cover
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (simple : ∀ j, (pieces j).Nodup)
    (steps : ∀ ⦃i x y⦄, Before pieces i x y → Before paths (parent i) x y)
    (separated : ∀ ⦃i j⦄, i ≠ j → parent i = parent j →
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) x y) ∨
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) y x))
    (starts ends : Finset (J × V))
    (cover : CrossedTwoStepExtensionCover paths pieces parent starts ends)
    (deleted : Finset (J × V))
    (coversExtensions : crossedExtensionDeletions pieces starts ends ⊆ deleted)
    (opposite : NoCrossedParentReturnUpTo paths (erasePieceIncidences pieces deleted) parent 1) :
    FullSevenReturnErasureSafe paths pieces parent deleted := by
  let kept := erasePieceIncidences pieces deleted
  have original {i : J} {x y : V} (step : Before kept i x y) : Before pieces i x y :=
    listBefore_of_sublist (simple i) (erasePieceIncidences_sublist pieces deleted i) step
  refine ⟨opposite,?_,?_⟩
  · intro i j a c u x z y w apart same aOther cOther distinct left first last right closes
    have before := steps (original left)
    have after : Before paths (parent i) y w := same.symm ▸ steps (original right)
    have reverse : Before paths (parent i) y x :=
      ⟨after.1,before.2.1,after.2.2.trans (closes.2.2.trans before.2.2)⟩
    rcases cover apart same aOther cOther distinct (original left).2.1 (original right).1 reverse
      (original first) (original last) ⟨u,original left⟩ ⟨w,original right⟩ with start | last'
    · exact (mem_erasePieceIncidences.mp left.1).2
        (coversExtensions (mem_crossedExtensionDeletions.mpr (Or.inl ⟨x,start,original left⟩)))
    · exact (mem_erasePieceIncidences.mp right.2.1).2
        (coversExtensions (mem_crossedExtensionDeletions.mpr (Or.inr ⟨y,last',original right⟩)))
  · intro i j a c u s t v z apart same _ _ _ arc river starts stops _
    rcases separated apart same with first | second
    · exact lt_asymm (first (original arc).2.1 (original river).2.1).2.2 stops.2.2
    · exact lt_asymm (second (original arc).1 (original river).1).2.2 starts.2.2

/-- The deletion rule prevents extensions of covered returns. On separated
pieces, nesting is already impossible, and opposite safety survives deletion. -/
theorem fullSevenReturnErasureSafe_of_extension_cover
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (simple : ∀ j, (pieces j).Nodup)
    (steps : ∀ ⦃i x y⦄, Before pieces i x y → Before paths (parent i) x y)
    (opposite : NoCrossedParentReturnUpTo paths pieces parent 1)
    (separated : ∀ ⦃i j⦄, i ≠ j → parent i = parent j →
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) x y) ∨
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) y x))
    (starts ends : Finset (J × V))
    (cover : CrossedTwoStepExtensionCover paths pieces parent starts ends) :
    FullSevenReturnErasureSafe paths pieces parent (crossedExtensionDeletions pieces starts ends) := by
  refine fullSevenReturnErasureSafe_of_joint_extension_cover (paths := paths) parent simple
    (fun {_ _ _} h => steps h) (fun {_ _} apart same => separated apart same) starts ends cover _ Subset.rfl ?_
  intro i j d apart same small v a other distinct x y reverse along
  exact opposite apart same small v a other distinct (mem_erasePieceIncidences.mp x).1
    (mem_erasePieceIncidences.mp y).1 reverse (fun t =>
      listBefore_of_sublist (simple (a t)) (erasePieceIncidences_sublist _ _ _) (along t))

end

/-- An endpoint selection and its actual erasure charge suffice for a
full-seven witness at the original budgets and original-average caps. -/
theorem regularization_list_frozen_full_seven_of_extension_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤16*p)
    (width : ∀ j : PackedBlockIndex cuts, (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (opposite : NoCrossedParentReturnUpTo paths (packedPathPiece indexes cuts) Sigma.fst 1)
    (separated : let pieces := packedPathPiece indexes cuts
      ∀ ⦃i j : PackedBlockIndex cuts⦄, i ≠ j → i.fst = j.fst →
        (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths i.fst x y) ∨
        (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths i.fst y x))
    (starts ends : Finset (PackedBlockIndex cuts × Fin n))
    (cover : CrossedTwoStepExtensionCover paths (packedPathPiece indexes cuts) Sigma.fst starts ends)
    (budget : (crossedExtensionDeletions (packedPathPiece indexes cuts) starts ends).card≤
      (∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let pieces := packedPathPiece indexes cuts
  let deleted := crossedExtensionDeletions pieces starts ends
  have steps {i x y} (step : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun i : PackedBlockIndex cuts => paths i.fst)
      (simple i.fst) List.filter_sublist step
  have safe := fullSevenReturnErasureSafe_of_extension_cover (fun i : PackedBlockIndex cuts => i.fst)
    (packedPathPiece_simple simple indexes cuts) (fun {_ _ _} => steps) opposite
    (fun {i j} => @separated i j) starts ends cover
  exact regularization_list_frozen_full_seven_of_return_erasure paths simple free hn hp dense long
    indexes cuts cutCount width deleted safe ((card_le_card inter_subset_right).trans budget)

/-- Distinct nonempty original paths also give a distinct nonempty witness. -/
theorem regularization_literal_frozen_full_seven_of_extension_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤16*p)
    (width : ∀ j : PackedBlockIndex cuts, (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (opposite : NoCrossedParentReturnUpTo paths (packedPathPiece indexes cuts) Sigma.fst 1)
    (separated : let pieces := packedPathPiece indexes cuts
      ∀ ⦃i j : PackedBlockIndex cuts⦄, i ≠ j → i.fst = j.fst →
        (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths i.fst x y) ∨
        (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths i.fst y x))
    (starts ends : Finset (PackedBlockIndex cuts × Fin n))
    (cover : CrossedTwoStepExtensionCover paths (packedPathPiece indexes cuts) Sigma.fst starts ends)
    (budget : (crossedExtensionDeletions (packedPathPiece indexes cuts) starts ends).card≤
      (∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_extension_cover paths simple free hn hp dense long
        indexes cuts cutCount width opposite separated starts ends cover budget

end OnlineReachabilityPreservers
