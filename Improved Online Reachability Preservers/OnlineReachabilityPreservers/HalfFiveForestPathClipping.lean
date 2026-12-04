import OnlineReachabilityPreservers.HalfFivePartnerForestGroups
import OnlineReachabilityPreservers.ShortReturnComponentClipping

/-! Charge branching and direct-opposite path clipping to one frozen budget. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Any restriction of the branching-deleted rows has zero remaining branching cost. -/
theorem multipleLaterPartnerCount_eq_zero_after_pruning {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} {rows kept : Fin p → List V} (simple : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (discardMultipleLaterPartners rows i)) :
    multipleLaterPartnerCount kept = 0 := by
  classical
  have original (i : Fin p) : (discardMultipleLaterPartners rows i).Sublist (rows i) :=
    List.filter_sublist
  unfold multipleLaterPartnerCount
  apply sum_eq_zero
  intro i _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v on
  have occurs := (sub i).subset (List.mem_toFinset.mp (mem_filter.mp on).1)
  have nonbranch : ¬ MultipleLaterOppositePartners rows i v := by
    exact of_decide_eq_true (List.mem_filter.mp occurs).2
  exact nonbranch ((mem_filter.mp on).2.of_sublists simple (fun i => (sub i).trans (original i)))

/-- Erasing the branching incidences charges precisely their original count. -/
theorem discardMultipleLaterPartners_mass {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) :
    (∑ i, (discardMultipleLaterPartners rows i).length) + multipleLaterPartnerCount rows =
      ∑ i, (rows i).length := by
  classical
  rw [multipleLaterPartnerCount,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have keptSimple : (discardMultipleLaterPartners rows i).Nodup :=
    List.filter_sublist.nodup (simple i)
  have eq : (discardMultipleLaterPartners rows i).toFinset =
      (rows i).toFinset.filter (fun x => ¬ MultipleLaterOppositePartners rows i x) := by
    ext x
    simp [discardMultipleLaterPartners]
  rw [← List.toFinset_card_of_nodup keptSimple,eq,
    ← List.toFinset_card_of_nodup (simple i),add_comm]
  exact card_filter_add_card_filter_not (fun x => MultipleLaterOppositePartners rows i x)

/-- After path clipping, charge just the branching cells still above
the original upper degree width. -/
theorem regularization_list_frozen_half_five_of_opposite_path_excess_and_high_degree_branching {n p : ℕ}
    (rows kept : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      M - (∑ i, (kept i).length) + shortReturnPathExcessMass kept L 4 +
        highDegreeBranchingCount (clipShortReturnPathComponents kept L 4) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let L := 4*M/p
  let S := ∑ i, (kept i).length
  let E := shortReturnPathExcessMass kept L 4
  let clipped := clipShortReturnPathComponents kept L 4
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have upper : S ≤ M := sum_le_sum (fun i _ => (sub i).length_le)
  have accounting : (∑ i, (clipped i).length) + E = S :=
    clipShortReturnPathComponents_mass kept keptSimple L 4
  have clipping := clipShortReturnPathComponents_sublist kept L 4
  have toRows (i : Fin p) : (clipped i).Sublist (rows i) := (clipping i).trans (sub i)
  have clippedSimple (i : Fin p) : (clipped i).Nodup := (toRows i).nodup (simple i)
  have clippedFree : HalfBridgeFree (Before clipped) 5 :=
    localOrderAdmissible_of_sublist (half := true) (k := 5) simple toRows free
  have room := clipShortReturnPathComponents_room kept keptSimple L 4
  change M-S+E+highDegreeBranchingCount clipped (4*M/n) ≤ M/4 at paid
  exact regularization_list_frozen_half_five_of_component_room_and_high_degree_branching
    (M := M) clipped clippedSimple clippedFree hn hp dense long (by omega) (Or.inl rfl) room (by omega)

/-- Delete overfull branching cells first, then clip recomputed
direct-opposite row components. -/
theorem regularization_list_frozen_half_five_of_high_degree_branching_then_opposite_path_excess {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      highDegreeBranchingCount rows (4*M/n) +
        shortReturnPathExcessMass (discardHighDegreeBranching rows (4*M/n)) (4*M/p) 4 ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let L := 4*M/p
  let kept := discardHighDegreeBranching rows (4*M/n)
  let E := shortReturnPathExcessMass kept L 4
  have mass : (∑ i, (kept i).length) + highDegreeBranchingCount rows (4*M/n) = M :=
    discardHighDegreeBranching_mass rows simple (4*M/n)
  have branchFree : highDegreeBranchingCount (clipShortReturnPathComponents kept L 4) (4*M/n) = 0 :=
    highDegreeBranchingCount_eq_zero_after_pruning simple (clipShortReturnPathComponents_sublist kept L 4)
  apply regularization_list_frozen_half_five_of_opposite_path_excess_and_high_degree_branching rows kept simple free
    (fun _ => List.filter_sublist) hn hp dense long
  change highDegreeBranchingCount rows (4*M/n)+E ≤ M/4 at paid
  change M-(∑ i, (kept i).length)+E+highDegreeBranchingCount (clipShortReturnPathComponents kept L 4) (4*M/n) ≤ M/4
  omega

/-- Clip each direct-opposite row component, then pay for branching
only on the surviving system. The two charges share the budget with
any earlier rowwise deletions. -/
theorem regularization_list_frozen_half_five_of_opposite_path_excess_after_sublist {n p : ℕ}
    (rows kept : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      M - (∑ i, (kept i).length) + shortReturnPathExcessMass kept L 4 +
        multipleLaterPartnerCount (clipShortReturnPathComponents kept L 4) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_opposite_path_excess_and_high_degree_branching
    rows kept simple free sub hn hp dense long
  dsimp only at paid ⊢
  exact (Nat.add_le_add_left (highDegreeBranchingCount_le _ _) _).trans paid

/-- Erase branching incidences first, then use only the path-component
excess still present in the recomputed rows. -/
theorem regularization_list_frozen_half_five_of_branching_then_opposite_path_excess {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      multipleLaterPartnerCount rows +
        shortReturnPathExcessMass (discardMultipleLaterPartners rows) (4*M/p) 4 ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let L := 4*M/p
  let kept := discardMultipleLaterPartners rows
  let E := shortReturnPathExcessMass kept L 4
  have mass : (∑ i, (kept i).length) + multipleLaterPartnerCount rows = M :=
    discardMultipleLaterPartners_mass rows simple
  have branchFree : multipleLaterPartnerCount (clipShortReturnPathComponents kept L 4) = 0 :=
    multipleLaterPartnerCount_eq_zero_after_pruning simple (clipShortReturnPathComponents_sublist kept L 4)
  apply regularization_list_frozen_half_five_of_opposite_path_excess_after_sublist rows kept simple free
    (fun _ => List.filter_sublist) hn hp dense long
  change multipleLaterPartnerCount rows+E ≤ M/4 at paid
  change M-(∑ i, (kept i).length)+E+multipleLaterPartnerCount (clipShortReturnPathComponents kept L 4) ≤ M/4
  omega

/-- The path-first certificate also gives distinct nonempty rows from
feasible distinct nonempty input. -/
theorem regularization_literal_frozen_half_five_of_opposite_path_excess_after_sublist {n p : ℕ}
    (rows kept : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (nonempty : ∀ i, rows i ≠ []) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      M - (∑ i, (kept i).length) + shortReturnPathExcessMass kept L 4 +
        multipleLaterPartnerCount (clipShortReturnPathComponents kept L 4) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 100)
    rows distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_half_five_of_opposite_path_excess_after_sublist
        rows kept simple free sub hn hp dense long paid

/-- The distinct nonempty version of the branching-first certificate. -/
theorem regularization_literal_frozen_half_five_of_branching_then_opposite_path_excess {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (nonempty : ∀ i, rows i ≠ []) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      multipleLaterPartnerCount rows +
        shortReturnPathExcessMass (discardMultipleLaterPartners rows) (4*M/p) 4 ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 100)
    rows distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_half_five_of_branching_then_opposite_path_excess
        rows simple free hn hp dense long paid

theorem regularization_literal_frozen_half_five_of_opposite_path_excess_and_high_degree_branching {n p : ℕ}
    (rows kept : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (nonempty : ∀ i, rows i ≠ []) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (sub : ∀ i, (kept i).Sublist (rows i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      let L := 4*M/p
      M - (∑ i, (kept i).length) + shortReturnPathExcessMass kept L 4 +
        highDegreeBranchingCount (clipShortReturnPathComponents kept L 4) (4*M/n) ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 100)
    rows distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_half_five_of_opposite_path_excess_and_high_degree_branching
        rows kept simple free sub hn hp dense long paid

theorem regularization_literal_frozen_half_five_of_high_degree_branching_then_opposite_path_excess {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (nonempty : ∀ i, rows i ≠ []) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : let M := ∑ i, (rows i).length
      highDegreeBranchingCount rows (4*M/n) +
        shortReturnPathExcessMass (discardHighDegreeBranching rows (4*M/n)) (4*M/p) 4 ≤ M/4) :
    let M := ∑ i, (rows i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 100*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 100)
    rows distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_half_five_of_high_degree_branching_then_opposite_path_excess
        rows simple free hn hp dense long paid

end OnlineReachabilityPreservers
