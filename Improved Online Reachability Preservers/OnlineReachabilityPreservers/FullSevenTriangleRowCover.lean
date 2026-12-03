import OnlineReachabilityPreservers.FullSevenSynchronizedCleaning

/-! Trim short original rows that meet every directed triangle. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Erase the suffix beyond each row's chosen width and count the incidences. -/
theorem exists_prefix_erasure_of_widths {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (width : Fin p → ℕ) :
    ∃ deleted : Finset (Fin p × Fin n),
      (∀ i, erasePieceIncidences paths deleted i = (paths i).take (width i)) ∧
      deleted.card = ∑ i, ((paths i).length-width i) := by
  let deleted : Finset (Fin p × Fin n) := univ.biUnion fun i =>
    ((paths i).drop (width i)).toFinset.image (i, ·)
  have deletedIff (i : Fin p) (v : Fin n) : (i,v) ∈ deleted ↔ v ∈ (paths i).drop (width i) := by
    constructor
    · intro member
      obtain ⟨j,_,on⟩ := mem_biUnion.mp member
      obtain ⟨w,present,equal⟩ := mem_image.mp on
      cases equal
      exact List.mem_toFinset.mp present
    · intro member
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨v,List.mem_toFinset.mpr member,rfl⟩⟩
  refine ⟨deleted,?_,?_⟩
  · intro i
    have splitSimple : ((paths i).take (width i) ++ (paths i).drop (width i)).Nodup := by
      simpa only [List.take_append_drop] using simple i
    have disjoint := splitSimple.disjoint
    rw [erasePieceIncidences]
    conv_lhs => rw [← List.take_append_drop (width i) (paths i), List.filter_append]
    conv_rhs => rw [← List.append_nil ((paths i).take (width i))]
    congr 1
    · apply List.filter_eq_self.mpr
      intro v onHead
      have outside : v ∉ (paths i).drop (width i) := fun onTail => disjoint onHead onTail
      simpa [deletedIff] using outside
    · apply List.filter_eq_nil_iff.mpr
      intro v onTail
      simp [deletedIff, onTail]
  · unfold deleted
    rw [card_biUnion]
    · apply sum_congr rfl
      intro i _
      rw [card_image_of_injective _ (fun _ _ same => congrArg Prod.snd same),
        List.toFinset_card_of_nodup (simple i).drop,List.length_drop]
    · intro i _ j _ apart
      refine disjoint_left.mpr ?_
      intro x a b
      obtain ⟨_,_,eqA⟩ := mem_image.mp a
      obtain ⟨_,_,eqB⟩ := mem_image.mp b
      exact apart (congrArg Prod.fst (eqA.trans eqB.symm))

/-- Erase the tail of each selected row at its exact incidence cost.
No strict comparison remains on a selected row. -/
theorem exists_tail_erasure_on_rows {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (selected : Finset (Fin p)) :
    ∃ deleted : Finset (Fin p × Fin n),
      (∀ i ∈ selected, ∀ x y, ¬Before (erasePieceIncidences paths deleted) i x y) ∧
      deleted.card = ∑ i ∈ selected, ((paths i).length-1) := by
  let width (i : Fin p) := if i ∈ selected then 1 else (paths i).length
  obtain ⟨deleted,kept,cost⟩ := exists_prefix_erasure_of_widths paths simple width
  refine ⟨deleted,?_,cost.trans ?_⟩
  · intro i chosen x y step
    have size : (erasePieceIncidences paths deleted i).length ≤ 1 := by
      rw [kept, List.length_take]
      simp [width, chosen]
    have within := List.idxOf_lt_length_of_mem step.2.1
    have strict := step.2.2
    omega
  · have filterSelected : (univ : Finset (Fin p)).filter (· ∈ selected) = selected := by
      ext i
      simp
    rw [← filterSelected, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases chosen : i ∈ selected <;> simp [width, chosen]

/-- Keep at most the first vertex on each selected row. If those rows
meet all directed triangles, the restriction has none. -/
theorem exists_triangle_erasure_of_row_cover {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (selected : Finset (Fin p))
    (hit : ∀ cycle : DirectedRowTriangle paths, ∃ i, cycle.row i ∈ selected) :
    ∃ deleted : Finset (Fin p × Fin n),
      IsEmpty (DirectedRowTriangle (erasePieceIncidences paths deleted)) ∧
      deleted.card = ∑ i ∈ selected, ((paths i).length-1) := by
  obtain ⟨deleted,noStep,cost⟩ := exists_tail_erasure_on_rows paths simple selected
  refine ⟨deleted,⟨fun cycle => ?_⟩,cost⟩
  have lift {i x y} (step : Before (erasePieceIncidences paths deleted) i x y) : Before paths i x y :=
    listBefore_of_sublist (simple i) (erasePieceIncidences_sublist _ _ _) step
  let original : DirectedRowTriangle paths := cycle.project id Function.injective_id id
    (fun {_ _ _} => lift)
  obtain ⟨i,chosen⟩ := hit original
  exact noStep (cycle.row i) chosen _ _ (cycle.step i)

/-- Full-seven cleaning follows whenever every original directed
triangle uses at least one row of length at most three. One quarter
of the mass pays for the preliminary erasure in the dense case. -/
theorem regularization_list_frozen_full_seven_of_triangle_short_row {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7)
    (hit : ∀ cycle : DirectedRowTriangle paths, ∃ i, (paths (cycle.row i)).length ≤ 3)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤46*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,keep,bound,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,cleanSimple,cleanFree,by omega,bound,caps⟩
  let selected := (univ : Finset (Fin p)).filter (fun i => (paths i).length ≤ 3)
  obtain ⟨deleted,triangleFree,cost⟩ := exists_triangle_erasure_of_row_cover paths simple selected (by
    intro cycle
    obtain ⟨i,length⟩ := hit cycle
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,length⟩⟩)
  have small : deleted.card ≤ 2*p := by
    rw [cost]
    calc
      _ ≤ ∑ _ ∈ selected, 2 := sum_le_sum fun i on => Nat.sub_le_sub_right (mem_filter.mp on).2 1
      _ = 2*selected.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 2 (by simpa using card_le_card (subset_univ selected))
  let kept := erasePieceIncidences paths deleted
  have sub (i : Fin p) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i : Fin p) := (sub i).nodup (simple i)
  have keptFree : BridgeFree (Before kept) 7 := by
    intro k allowed
    exact ⟨fun bridge => (free allowed).false (bridge.mapPaths id Function.injective_id
      (fun i _ _ => listBefore_of_sublist (simple i) (sub i)))⟩
  have mass : (∑ i, (kept i).length)+(pieceIncidences paths univ ∩ deleted).card = M :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  have le := card_le_card (inter_subset_right : pieceIncidences paths univ ∩ deleted ⊆ deleted)
  have enough : 8*max n p ≤ M := (Nat.lt_of_not_ge low).le
  have nFit : 8*n ≤ M := (Nat.mul_le_mul_left 8 (le_max_left n p)).trans enough
  have pFit : 8*p ≤ M := (Nat.mul_le_mul_left 8 (le_max_right n p)).trans enough
  exact regularization_list_frozen_full_seven_of_synchronized_kept_mass (a := 3) (b := 4) (retention := 46)
    kept keptSimple keptFree triangleFree hn hp nFit pFit (by decide) (by decide)
    (by omega) (by omega) (by dsimp only; norm_num)

/-- The short-row triangle condition also gives a distinct nonempty witness. -/
theorem regularization_literal_frozen_full_seven_of_triangle_short_row {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hit : ∀ cycle : DirectedRowTriangle paths, ∃ i, (paths (cycle.row i)).length ≤ 3)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤46*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 46)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_triangle_short_row paths simple free hit hn hp dense long

end OnlineReachabilityPreservers
