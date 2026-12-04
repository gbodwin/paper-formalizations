import OnlineReachabilityPreservers.HalfFiveHybridOppositeCleaning
import OnlineReachabilityPreservers.ShortReturnComponentClipping

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section Clipping

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [LinearOrder V]

/-- Keep marked rows and clip direct-opposite components in other rows. -/
def clipUnmarkedOppositeComponents (rows : I → List V) (marked : Finset I)
    (width : ℕ) (i : I) : List V :=
  if i ∈ marked then rows i else clipShortReturnPathComponents rows width 4 i

/-- Count only the excess incidences in unmarked rows. -/
def unmarkedOppositePathExcess (rows : I → List V) (marked : Finset I) (width : ℕ) : ℕ :=
  ∑ i, if i ∈ marked then 0 else
    ∑ group ∈ linkedGroupComponents (rows i).toFinset (shortReturnRowGraph rows 4 i),
      (group.card - width)

theorem clipUnmarkedOppositeComponents_sublist (rows : I → List V)
    (marked : Finset I) (width : ℕ) (i : I) :
    (clipUnmarkedOppositeComponents rows marked width i).Sublist (rows i) := by
  by_cases h : i ∈ marked
  · simp [clipUnmarkedOppositeComponents,h]
  · simpa [clipUnmarkedOppositeComponents,h] using clipShortReturnPathComponents_sublist rows width 4 i

private theorem clipUnmarkedOppositeComponents_vertices (rows : I → List V)
    (marked : Finset I) (width : ℕ) (i : I) (unmarked : i ∉ marked) :
    (clipUnmarkedOppositeComponents rows marked width i).toFinset =
      selectLinkedGroups (rows i).toFinset (shortReturnRowGraph rows 4 i) width := by
  rw [clipUnmarkedOppositeComponents,ite_eq_right unmarked]
  ext x
  change x ∈ ((rows i).filter (fun v => decide (v ∈
    selectLinkedGroups (rows i).toFinset (shortReturnRowGraph rows 4 i) width))).toFinset ↔ _
  rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp
    (selectLinkedGroups_subset (rows i).toFinset (shortReturnRowGraph rows 4 i) width h),h⟩⟩

/-- Leaving the marked rows intact changes the clipping bill by precisely
their component excess, and every surviving unmarked component fits. -/
theorem clipUnmarkedOppositeComponents_spec (rows : I → List V)
    (simple : ∀ i, (rows i).Nodup) (marked : Finset I) (width : ℕ) :
    let clipped := clipUnmarkedOppositeComponents rows marked width
    (∀ i ∉ marked, ∀ v ∈ clipped i, (shortReturnRowComponent clipped 4 i v).card ≤ width) ∧
    (∑ i, (clipped i).length) + unmarkedOppositePathExcess rows marked width =
      ∑ i, (rows i).length := by
  let clipped := clipUnmarkedOppositeComponents rows marked width
  have sub := clipUnmarkedOppositeComponents_sublist rows marked width
  refine ⟨?_,?_⟩
  · intro i unmarked v on
    let selected := selectLinkedGroups (rows i).toFinset (shortReturnRowGraph rows 4 i) width
    have vertices : (clipped i).toFinset = selected :=
      clipUnmarkedOppositeComponents_vertices rows marked width i unmarked
    have included : shortReturnRowComponent clipped 4 i v ⊆ selected ∩ shortReturnRowComponent rows 4 i v := by
      intro x onComponent
      have appears : x ∈ (clipped i).toFinset := (mem_filter.mp onComponent).1
      exact mem_inter.mpr ⟨vertices ▸ appears,
        shortReturnRowComponent_subset_of_sublist simple sub 4 i v onComponent⟩
    have count := selectLinkedGroups_component_card (rows i).toFinset
      (shortReturnRowGraph rows 4 i) width (List.mem_toFinset.mpr ((sub i).subset on))
    exact (card_le_card included).trans (count.trans_le (min_le_left _ _))
  · rw [unmarkedOppositePathExcess,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ marked
    · simp [clipUnmarkedOppositeComponents,h]
    · rw [ite_eq_right h,← List.toFinset_card_of_nodup ((sub i).nodup (simple i)),
        clipUnmarkedOppositeComponents_vertices rows marked width i h,
        ← List.toFinset_card_of_nodup (simple i)]
      exact selectLinkedGroups_card_add_excess (rows i).toFinset
        (shortReturnRowGraph rows 4 i) width

end Clipping

/-- Only the unmarked direct-opposite components enter the clipping bill.
Charge high-degree branching on the actual post-clipping rows. -/
theorem regularization_list_frozen_half_five_of_unmarked_opposite_excess_and_high_degree_branching
    {n p : ℕ} (rows kept : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (marked : Finset (Fin p)) (mate : Fin p → Fin p)
    (matched : MarkedOppositePartners rows marked mate)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      M - (∑ i, (kept i).length) + unmarkedOppositePathExcess kept marked L +
        highDegreeBranchingCount (clipUnmarkedOppositeComponents kept marked L) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let L := 4*M/p
  let S := ∑ i, (kept i).length
  let E := unmarkedOppositePathExcess kept marked L
  let clipped := clipUnmarkedOppositeComponents kept marked L
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have upper : S ≤ M := sum_le_sum (fun i _ => (sub i).length_le)
  obtain ⟨room,accounting⟩ := clipUnmarkedOppositeComponents_spec kept keptSimple marked L
  have toRows (i : Fin p) : (clipped i).Sublist (rows i) :=
    (clipUnmarkedOppositeComponents_sublist kept marked L i).trans (sub i)
  have clippedSimple (i : Fin p) : (clipped i).Nodup := (toRows i).nodup (simple i)
  have clippedFree : HalfBridgeFree (Before clipped) 5 :=
    localOrderAdmissible_of_sublist (half := true) (k := 5) simple toRows free
  have clippedMatched : MarkedOppositePartners clipped marked mate :=
    matched.of_project id (fun {i _ _} step => listBefore_of_sublist (simple i) (toRows i) step)
  change M-S+E+highDegreeBranchingCount clipped (4*M/n) ≤ M/4 at paid
  change (∑ i, (clipped i).length) + E = S at accounting
  exact regularization_list_frozen_half_five_of_marked_opposite_partners_and_high_degree_branching
    (M := M) clipped clippedSimple clippedFree hn hp dense long (by omega) marked mate
    clippedMatched room (by omega)

/-- The marked-partner clipping test also yields distinct nonempty output paths. -/
theorem regularization_literal_frozen_half_five_of_unmarked_opposite_excess_and_high_degree_branching
    {n p : ℕ} (rows kept : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (nonempty : ∀ i, rows i ≠ []) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (marked : Finset (Fin p)) (mate : Fin p → Fin p)
    (matched : MarkedOppositePartners rows marked mate)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      M - (∑ i, (kept i).length) + unmarkedOppositePathExcess kept marked L +
        highDegreeBranchingCount (clipUnmarkedOppositeComponents kept marked L) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 100)
    rows distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_half_five_of_unmarked_opposite_excess_and_high_degree_branching
        rows kept simple free sub hn hp dense long marked mate matched paid

end OnlineReachabilityPreservers
