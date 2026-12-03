import OnlineReachabilityPreservers.FullSevenExtensionErasure

/-! A smaller cut budget for ordinary consecutive blocks permits more erasures. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- A one-edge return would use two common vertices on different
original rows, so unique intersections exclude it at every width. -/
theorem splitListPaths_no_one_step_return_of_unique_intersections {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) (L : ℕ) :
    NoCrossedParentReturnUpTo paths (splitListPaths paths L) Sigma.fst 1 := by
  intro i j d _ _ small v a other _ _ _ backward along
  have dCases : d = 0 ∨ d = 1 := by omega
  rcases dCases with rfl | rfl
  · exact listBefore_ne backward (congrArg v (Fin.ext rfl))
  have forward : Before paths (a 0).fst (v 0) (v 1) :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex paths L => paths j.fst)
      (simple (a 0).fst) List.filter_sublist (along 0)
  exact listBefore_ne backward
    (unique (other 0) backward.1 forward.2.1 backward.2.1 forward.1)

/-- Consecutive width blocks need at most (8p/31) extra rows in the
dense regime. A repair mask may erase a third of the original
incidences and still leave enough mass for both original budgets and caps. -/
theorem regularization_list_frozen_full_seven_of_contiguous_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (repair : let L := 4*(∑ i, (paths i).length)/p
      let pieces := splitListPaths paths L
      ∃ deleted : Finset (ListBlockIndex paths L × Fin n),
        BridgeFree (Before (erasePieceIncidences pieces deleted)) 7 ∧
        (pieceIncidences pieces univ ∩ deleted).card ≤ (∑ i, (paths i).length)/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have high : 8*max n p ≤ M := (Nat.lt_of_not_ge low).le
  have vn : 8*n ≤ M := (Nat.mul_le_mul_left 8 (le_max_left _ _)).trans high
  have rp : 8*p ≤ M := (Nat.mul_le_mul_left 8 (le_max_right _ _)).trans high
  let L := 4*M/p
  have widthPos : 0<L := (four_average_width hp long).1
  let J := ListBlockIndex paths L
  let pieces := splitListPaths paths L
  obtain ⟨deleted,keptFree,lost⟩ := repair
  let kept := erasePieceIncidences pieces deleted
  let K := ∑ j, (kept j).length
  have pieceSimple (i : J) : (pieces i).Nodup := List.filter_sublist.nodup (simple i.fst)
  have counted : K+(pieceIncidences pieces univ ∩ deleted).card=M :=
    (erasePieceIncidences_mass_add_loss pieceSimple univ deleted).trans (splitListPaths_size paths simple L)
  change (pieceIncidences pieces univ ∩ deleted).card ≤ M/3 at lost
  have enough : 2*M≤3*K := by omega
  have raw := blockIndex_card_precise (fun i => (paths i).toFinset) widthPos
  simp only [List.toFinset_card_of_nodup (simple _),Fintype.card_fin] at raw
  change Fintype.card J ≤ p+M/L at raw
  have count : 31*(univ : Finset J).card≤39*p := by
    rw [card_univ]
    have cap := large_average_width_budget hp rp
    change 31*(M/L)≤8*p at cap
    omega
  obtain ⟨B,_,rowsFit,paid⟩ := trim_weights_ratio univ (fun i => (kept i).length)
    (by decide : 31≤39) count
  let rows (i : B) := kept i.val
  let T := ∑ i, (rows i).length
  have trimMass : T=∑ i ∈ B, (kept i).length := B.sum_coe_sort (fun i => (kept i).length)
  rw [←trimMass] at paid
  change 31*K ≤ 39*T at paid
  have trimUpper : T≤M := by
    rw [trimMass]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)).trans
      (by omega : K≤M)
  have combine : 62*M≤117*T := by omega
  have realCombine : (62:ℝ)*M≤117*(T:ℝ) := by exact_mod_cast combine
  have floor : (62:ℝ)/117*(M:ℝ)≤T := by linarith only [realCombine]
  have rowSimple (i : B) : (rows i).Nodup :=
    (erasePieceIncidences_sublist pieces deleted i.val).nodup (pieceSimple i.val)
  have rowFree : BridgeFree (Before rows) 7 := by
    intro d small
    exact ⟨fun bridge => (keptFree small).false
      (bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))⟩
  have rowLength (i : B) : (rows i).length≤L :=
    (erasePieceIncidences_sublist pieces deleted i.val).length_le.trans
      (localPathBlock_length (paths i.val.fst) (simple i.val.fst) widthPos i.val.snd.val)
  exact regularization_list_frozen_full_of_width_capped_rows rows rowSimple rowFree hn hp vn long
    (retention := 104) (by decide) (by simpa only [Fintype.card_coe] using rowsFit)
    rowLength trimUpper floor (by norm_num)

/-- Consecutive width blocks need at most (8p/31) extra rows in the
dense regime. An extension mask may erase a third of the original
incidences and still leave enough mass for both original budgets and caps. -/
theorem regularization_list_frozen_full_seven_of_contiguous_extension_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (opposite : let L := 4*(∑ i, (paths i).length)/p
      NoCrossedParentReturnUpTo paths (splitListPaths paths L) Sigma.fst 1)
    (budget : let L := 4*(∑ i, (paths i).length)/p
      let pieces := splitListPaths paths L
      ∃ starts ends, CrossedTwoStepExtensionCover paths pieces Sigma.fst starts ends ∧
        (crossedExtensionDeletions pieces starts ends).card ≤ (∑ i, (paths i).length)/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_contiguous_erasure paths simple free hn hp dense long ?_
  let L := 4*(∑ i, (paths i).length)/p
  let J := ListBlockIndex paths L
  let pieces := splitListPaths paths L
  obtain ⟨starts,ends,cover,charge⟩ := budget
  let deleted := crossedExtensionDeletions pieces starts ends
  have pieceSimple (i : J) : (pieces i).Nodup := List.filter_sublist.nodup (simple i.fst)
  have steps {i x y} (step : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : J => paths j.fst) (simple i.fst) List.filter_sublist step
  have safe := fullSevenReturnErasureSafe_of_extension_cover (fun i : J => i.fst)
    pieceSimple (fun {_ _ _} => steps) opposite
    (fun {_ _} apart same => (listBlocks_ordered paths L apart same).imp id
      (fun backward {_ _} x y => backward y x)) starts ends cover
  refine ⟨deleted,?_,(card_le_card inter_subset_right).trans charge⟩
  exact fullBridgeFree_after_seven_return_erasure (fun i : J => i.fst)
    pieceSimple (fun {_ _ _} => steps) (fun {_ _ _} => splitListPaths_disjoint) free deleted safe

/-- The same contiguous repair with distinct nonempty original rows. -/
theorem regularization_literal_frozen_full_seven_of_contiguous_extension_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (opposite : let L := 4*(∑ i, (paths i).length)/p
      NoCrossedParentReturnUpTo paths (splitListPaths paths L) Sigma.fst 1)
    (budget : let L := 4*(∑ i, (paths i).length)/p
      let pieces := splitListPaths paths L
      ∃ starts ends, CrossedTwoStepExtensionCover paths pieces Sigma.fst starts ends ∧
        (crossedExtensionDeletions pieces starts ends).card ≤ (∑ i, (paths i).length)/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_contiguous_extension_cover paths simple free hn hp dense long
        opposite budget

/-- With unique intersections, there is no opposite-return condition left
to test. The sum of the cheaper extension costs over the distinct pairs
of the standard width blocks can pay the entire deletion budget. -/
theorem regularization_list_frozen_full_seven_of_contiguous_extension_pair_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (budget : let M := ∑ i, (paths i).length
      let pieces := splitListPaths paths (4*M/p)
      (∑ e ∈ extendibleCrossingPairs paths pieces Sigma.fst,
        min ((pieces e.1.1).idxOf e.1.2) ((pieces e.2.1).length - ((pieces e.2.1).idxOf e.2.2 + 1))) ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_contiguous_extension_cover paths simple free hn hp dense long
    (splitListPaths_no_one_step_return_of_unique_intersections paths simple unique _) ?_
  obtain ⟨starts,ends,cover,cost⟩ := exists_crossedTwoStepExtensionCover_of_pair_charge
    paths (splitListPaths paths (4*(∑ i, (paths i).length)/p)) Sigma.fst
  exact ⟨starts,ends,cover,cost.trans budget⟩

end OnlineReachabilityPreservers
