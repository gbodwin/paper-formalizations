import OnlineReachabilityPreservers.HalfFiveHybridOppositeCleaning
import OnlineReachabilityPreservers.ShortReturnOverflow

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section

variable {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
variable {rows : Fin p → List V} {mate : Fin p → V → Option (Fin p)}

/-- The row labels that do not belong to a protected cohort. -/
def unmarkedOppositeLabels (rows : Fin p → List V) (mate : Fin p → V → Option (Fin p))
    (i : Fin p) : Finset V :=
  (rows i).toFinset.filter (fun x => mate i x = none)

/-- Keep the protected incidences and clip each component of the others. -/
def clipUnmarkedOppositeCohorts (rows : Fin p → List V) (mate : Fin p → V → Option (Fin p))
    (width : ℕ) (i : Fin p) : List V :=
  (rows i).filter fun x => decide (mate i x ≠ none ∨ x ∈ selectLinkedGroups
    (unmarkedOppositeLabels rows mate i) (shortReturnRowGraph rows 4 i) width)

/-- Sum only the incidence excess of the unmarked components. -/
def unmarkedOppositeCohortExcess (rows : Fin p → List V) (mate : Fin p → V → Option (Fin p))
    (width : ℕ) : ℕ :=
  ∑ i, ∑ group ∈ linkedGroupComponents (unmarkedOppositeLabels rows mate i)
      (shortReturnRowGraph rows 4 i), (group.card - width)

theorem clipUnmarkedOppositeCohorts_sublist (rows : Fin p → List V)
    (mate : Fin p → V → Option (Fin p)) (width : ℕ) (i : Fin p) :
    (clipUnmarkedOppositeCohorts rows mate width i).Sublist (rows i) :=
  List.filter_sublist

/-- With compatible marks the retained unmarked components fit, and
the clipping bill counts the lost incidences exactly. -/
theorem clipUnmarkedOppositeCohorts_spec (simple : ∀ i, (rows i).Nodup)
    (matched : MarkedOppositeCohorts rows mate) (width : ℕ) :
    let clipped := clipUnmarkedOppositeCohorts rows mate width
    (∀ i, ∀ x ∈ clipped i, mate i x = none → (shortReturnRowComponent clipped 4 i x).card ≤ width) ∧
    (∑ i, (clipped i).length) + unmarkedOppositeCohortExcess rows mate width =
      ∑ i, (rows i).length := by
  let clipped := clipUnmarkedOppositeCohorts rows mate width
  let selected (i : Fin p) := selectLinkedGroups (unmarkedOppositeLabels rows mate i)
    (shortReturnRowGraph rows 4 i) width
  have sub := clipUnmarkedOppositeCohorts_sublist rows mate width
  have selectedSub (i : Fin p) : selected i ⊆ unmarkedOppositeLabels rows mate i :=
    selectLinkedGroups_subset _ _ _
  refine ⟨?_,?_⟩
  · intro i x on noneX
    have original : x ∈ unmarkedOppositeLabels rows mate i :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr ((sub i).subset on),noneX⟩
    have included : shortReturnRowComponent clipped 4 i x ⊆
        selected i ∩ linkedGroupComponent (unmarkedOppositeLabels rows mate i) (shortReturnRowGraph rows 4 i) x := by
      intro y inComponent
      have originalY := shortReturnRowComponent_subset_of_sublist simple sub 4 i x inComponent
      have noneY := (matched.eq_of_component originalY).trans noneX
      have onY : y ∈ clipped i := List.mem_toFinset.mp (mem_filter.mp inComponent).1
      have keepY := of_decide_eq_true (List.mem_filter.mp onY).2
      have chosenY : y ∈ selected i := keepY.resolve_left (not_not_intro noneY)
      exact mem_inter.mpr ⟨chosenY,mem_filter.mpr ⟨selectedSub i chosenY,(mem_filter.mp originalY).2⟩⟩
    have bound := selectLinkedGroups_component_card (unmarkedOppositeLabels rows mate i)
      (shortReturnRowGraph rows 4 i) width original
    exact (card_le_card included).trans (bound.trans_le (min_le_left _ _))
  · rw [unmarkedOppositeCohortExcess,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    let markedLabels := (rows i).toFinset.filter (fun x => mate i x ≠ none)
    have unionEq : (clipped i).toFinset = markedLabels ∪ selected i := by
      ext x
      simp only [clipped,clipUnmarkedOppositeCohorts,markedLabels,List.mem_toFinset,List.mem_filter,
        decide_eq_true_eq,mem_union,mem_filter]
      constructor
      · rintro ⟨original,mark | keep⟩
        · exact Or.inl ⟨original,mark⟩
        · exact Or.inr keep
      · rintro (⟨original,mark⟩ | keep)
        · exact ⟨original,Or.inl mark⟩
        · exact ⟨List.mem_toFinset.mp (mem_filter.mp (selectedSub i keep)).1,Or.inr keep⟩
    have disjoint : Disjoint markedLabels (selected i) :=
      disjoint_left.mpr fun _ a b => (mem_filter.mp a).2 (mem_filter.mp (selectedSub i b)).2
    have total : markedLabels.card + (unmarkedOppositeLabels rows mate i).card = (rows i).toFinset.card := by
      rw [add_comm]
      exact card_filter_add_card_filter_not (fun x => mate i x = none)
    have excess := selectLinkedGroups_card_add_excess (unmarkedOppositeLabels rows mate i)
      (shortReturnRowGraph rows 4 i) width
    rw [← List.toFinset_card_of_nodup ((sub i).nodup (simple i)),unionEq,card_union_of_disjoint disjoint,
      ← List.toFinset_card_of_nodup (simple i)]
    change markedLabels.card + (selected i).card + _ = _
    change (selected i).card + _ = _ at excess
    omega

end

/-- Only the unmarked direct-opposite components enter the clipping bill.
Charge high-degree branching on the actual post-clipping rows. -/
theorem regularization_list_frozen_half_five_of_unmarked_cohort_excess_and_high_degree_branching_after_sublist
    {n p : ℕ} (rows kept : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts kept mate)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      M - (∑ i, (kept i).length) + unmarkedOppositeCohortExcess kept mate L +
        highDegreeBranchingCount (clipUnmarkedOppositeCohorts kept mate L) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let L := 4*M/p
  let S := ∑ i, (kept i).length
  let E := unmarkedOppositeCohortExcess kept mate L
  let clipped := clipUnmarkedOppositeCohorts kept mate L
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have upper : S ≤ M := sum_le_sum (fun i _ => (sub i).length_le)
  obtain ⟨room,accounting⟩ := clipUnmarkedOppositeCohorts_spec keptSimple matched L
  have toRows (i : Fin p) : (clipped i).Sublist (rows i) :=
    (clipUnmarkedOppositeCohorts_sublist kept mate L i).trans (sub i)
  have clippedSimple (i : Fin p) : (clipped i).Nodup := (toRows i).nodup (simple i)
  have clippedFree : HalfBridgeFree (Before clipped) 5 :=
    localOrderAdmissible_of_sublist (half := true) (k := 5) simple toRows free
  have clippedMatched : MarkedOppositeCohorts clipped mate :=
    matched.of_project id (fun {i _ _} step =>
      listBefore_of_sublist (keptSimple i) (clipUnmarkedOppositeCohorts_sublist kept mate L i) step)
  change M-S+E+highDegreeBranchingCount clipped (4*M/n) ≤ M/4 at paid
  change (∑ i, (clipped i).length) + E = S at accounting
  exact regularization_list_frozen_half_five_of_marked_opposite_cohorts_and_high_degree_branching
    (M := M) clipped clippedSimple clippedFree hn hp dense long (by omega) mate
    clippedMatched room (by omega)

/-- Only the unmarked direct-opposite components enter the clipping bill.
Charge high-degree branching on the actual post-clipping rows. -/
theorem regularization_list_frozen_half_five_of_unmarked_cohort_excess_and_high_degree_branching
    {n p : ℕ} (rows kept : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (mate : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows mate)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      M - (∑ i, (kept i).length) + unmarkedOppositeCohortExcess kept mate L +
        highDegreeBranchingCount (clipUnmarkedOppositeCohorts kept mate L) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_unmarked_cohort_excess_and_high_degree_branching_after_sublist
    rows kept simple free sub hn hp dense long mate
    (matched.of_project id (fun {i _ _} step => listBefore_of_sublist (simple i) (sub i) step)) paid

/-- Mark every reciprocal opposite cohort of the actual retained rows, then
charge only the unmarked excess and the recomputed high-degree branching. -/
theorem regularization_list_frozen_half_five_of_reciprocal_cohort_excess
    {n p : ℕ} (rows kept : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      let mate := markReciprocalOppositeCohorts kept
      M - (∑ i, (kept i).length) + unmarkedOppositeCohortExcess kept mate L +
        highDegreeBranchingCount (clipUnmarkedOppositeCohorts kept mate L) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_unmarked_cohort_excess_and_high_degree_branching_after_sublist
    rows kept simple free sub hn hp dense long (markReciprocalOppositeCohorts kept)
    (markedOppositeCohorts_markReciprocalOppositeCohorts kept) paid

end OnlineReachabilityPreservers
