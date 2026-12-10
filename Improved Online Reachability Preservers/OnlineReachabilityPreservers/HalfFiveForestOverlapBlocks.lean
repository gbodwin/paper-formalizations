import OnlineReachabilityPreservers.HalfFiveBlockInitialPotential
import OnlineReachabilityPreservers.HalfFiveLaterReverseContacts
import OnlineReachabilityPreservers.HalfFivePackedVertexCohorts

/-! Combine forest and overlap repairs on closed blocks at half cutoff five. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section Repair

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Account for branching only on the unmarked rows, then restore all
compatible protected cells. -/
theorem exists_forest_partner_repair_with_protected_cells (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      2 * (∑ i, (rows i).length) + protectedIncidenceCount rows marks ≤
        3 * (∑ i, (kept i).length) +
          2 * multipleLaterPartnerCount (unmarkedOppositeRows rows marks) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  obtain ⟨small, smallSub, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_of_branching_count residual (fun i => (sub i).nodup (simple i))
  obtain ⟨kept, keptSub, allMarked, partnerUnique, original, retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  simp only [residual] at mass
  exact ⟨kept, keptSub, allMarked, partnerUnique, by omega⟩

/-- In a block, choose between the overlap bounds and the forest
repair with the same compatible marking. -/
noncomputable def oppositePartnerRepairBoundWithForest (rows : Fin p → List V) : ℕ :=
  let marks := maximalCompatibleOppositeMarks rows
  let M := ∑ i, (rows i).length
  let P := protectedIncidenceCount rows marks
  let B := multipleLaterPartnerCount (unmarkedOppositeRows rows marks)
  max (oppositePartnerRepairBoundWithInitialPotential rows) ((2 * M + P - 2 * B + 2) / 3)

theorem exists_partner_repair_at_bound_with_forest (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      oppositePartnerRepairBoundWithForest rows ≤ ∑ i, (kept i).length := by
  unfold oppositePartnerRepairBoundWithForest
  apply exists_partner_repair_of_max rows
  · exact exists_partner_repair_at_bound_with_initial_potential rows simple
  · obtain ⟨kept, sub, _, unique, mass⟩ := exists_forest_partner_repair_with_protected_cells rows simple
      (maximalCompatibleOppositeMarks rows) (maximalCompatibleOppositeMarks_compatible rows)
    refine ⟨kept, sub, unique, ?_⟩
    omega

theorem exists_partner_repair_of_oppositeQuartetBlocks_with_forest (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      (∑ c, oppositePartnerRepairBoundWithForest
        (oppositeBlockRows rows (oppositeQuartetBlock rows) c)) ≤ ∑ i, (kept i).length := by
  apply exists_opposite_partner_repair_of_blockwise_bounds rows simple _ (oppositeQuartetBlocks_closed rows) _
  intro c
  exact exists_partner_repair_at_bound_with_forest _ (fun i => List.filter_sublist.nodup (simple i))

/-- If every unmarked opposite pair shares at least eight labels,
the number of branching cells is at most one seventh of the unmarked mass. -/
theorem exists_four_sevenths_forest_partner_repair_of_long_unmarked_overlaps
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (large : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      8 ≤ (((unmarkedOppositeRows rows marks) a.1).toFinset ∩
        ((unmarkedOppositeRows rows marks) a.2).toFinset).card) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      4 * (∑ i, (rows i).length) + 3 * protectedIncidenceCount rows marks ≤
        7 * (∑ i, (kept i).length) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have charge := multipleLaterPartnerCount_mul_le_mass_of_long_common (t := 7)
    residual residualFree (by decide) large
  obtain ⟨small, smallSub, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_of_branching_count residual (fun i => (sub i).nodup (simple i))
  obtain ⟨kept, keptSub, allMarked, partnerUnique, original, retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  simp only [residual] at charge mass
  exact ⟨kept, keptSub, allMarked, partnerUnique, by omega⟩

/-- Each branching cell can be charged to one opposite pair. When each
pair has at least t + 1 labels, that pair supplies at least t units. -/
theorem multipleLaterPartnerCount_mul_le_initial_overlap_charge (rows : Fin p → List V)
    (free : HalfBridgeFree (Before rows) 3) (t : ℕ)
    (large : ∀ a ∈ orderedOppositePairs rows,
      t + 1 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card) :
    t * multipleLaterPartnerCount rows ≤ oppositePairOverlapPotential rows := by
  calc
    _ ≤ t * (orderedOppositePairs rows).card :=
      Nat.mul_le_mul_left _ (multipleLaterPartnerCount_le_pairs rows free (by decide))
    _ = ∑ _ ∈ orderedOppositePairs rows, t := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun a on => by
      change t ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 1
      have width := large a on
      omega

/-- A boundary or marking credit lets seven-label opposite pairs
use the same original-average fitting threshold. -/
theorem exists_nine_sixteenths_forest_partner_repair_of_long_overlaps_and_credit
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (large : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      7 ≤ (((unmarkedOppositeRows rows marks) a.1).toFinset ∩
        ((unmarkedOppositeRows rows marks) a.2).toFinset).card)
    (credit : (∑ i, (rows i).length) ≤ 64 * protectedIncidenceCount rows marks +
      16 * (firstOrLatestCells (unmarkedOppositeRows rows marks)).card) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      9 * (∑ i, (rows i).length) ≤ 16 * (∑ i, (kept i).length) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  have residualFree : HalfBridgeFree (Before residual) 3 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  have cost := multipleLaterPartnerCount_mul_le_initial_overlap_charge residual residualFree 6 large
  have boundary := oppositePairOverlapPotential_add_first_or_latest_le_mass
    (fun i => (sub i).nodup (simple i)) residualFree
  obtain ⟨small, smallSub, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_of_branching_count residual (fun i => (sub i).nodup (simple i))
  obtain ⟨kept, keptSub, allMarked, partnerUnique, original, retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  simp only [residual] at cost boundary mass
  exact ⟨kept, keptSub, allMarked, partnerUnique, by omega⟩

end Repair

/-- Fit the original budgets and caps from the sum of the individually
chosen repair bounds. -/
theorem regularization_list_frozen_half_five_of_oppositeQuartetBlocks_with_forest {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (paid : 9 * (∑ i, (rows i).length) ≤
      16 * (∑ c, oppositePartnerRepairBoundWithForest (oppositeBlockRows rows (oppositeQuartetBlock rows) c))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass rows simple free hn hp dense long
  obtain ⟨kept, sub, unique, mass⟩ := exists_partner_repair_of_oppositeQuartetBlocks_with_forest rows simple
  exact ⟨kept, sub, unique, paid.trans (Nat.mul_le_mul_left _ mass)⟩

/-- Long unmarked opposite pairs can use the forest repair at the
original widths. -/
theorem regularization_list_frozen_half_five_of_long_unmarked_overlaps {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (large : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      8 ≤ (((unmarkedOppositeRows rows marks) a.1).toFinset ∩
        ((unmarkedOppositeRows rows marks) a.2).toFinset).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, _, unique, mass⟩ :=
    exists_four_sevenths_forest_partner_repair_of_long_unmarked_overlaps rows simple freeThree marks matched large
  exact ⟨kept, sub, unique, by omega⟩

/-- Apply the original-average fit to seven-label pairs with sufficient credit. -/
theorem regularization_list_frozen_half_five_of_long_overlaps_and_credit {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (marks : Fin p → Fin n → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (large : ∀ a ∈ orderedOppositePairs (unmarkedOppositeRows rows marks),
      7 ≤ (((unmarkedOppositeRows rows marks) a.1).toFinset ∩
        ((unmarkedOppositeRows rows marks) a.2).toFinset).card)
    (credit : (∑ i, (rows i).length) ≤ 64 * protectedIncidenceCount rows marks +
      16 * (firstOrLatestCells (unmarkedOppositeRows rows marks)).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, _, unique, mass⟩ :=
    exists_nine_sixteenths_forest_partner_repair_of_long_overlaps_and_credit rows simple freeThree marks matched large credit
  exact ⟨kept, sub, unique, mass⟩

/-- The short and long overlap repairs can be combined across closed
blocks. The overlap size hypothesis is local to each block. -/
theorem exists_four_sevenths_partner_repair_of_short_or_long_blocks {V C : Type*}
    [Fintype V] [LinearOrder V] [Fintype C] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 3) ∨
      (∀ a ∈ orderedOppositePairs piece, 8 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      4 * (∑ i, (rows i).length) ≤ 7 * (∑ i, (kept i).length) := by
  let piece c := oppositeBlockRows rows block c
  have localRepair (c : C) : ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (piece c i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      4 * (∑ i, (piece c i).length) ≤ 7 * (∑ i, (kept i).length) := by
    have pieceSimple (i : Fin p) : (piece c i).Nodup := List.filter_sublist.nodup (simple i)
    have pieceFree : HalfBridgeFree (Before (piece c)) 3 :=
      localOrderAdmissible_of_sublist (half := true) simple (fun _ => List.filter_sublist) free
    rcases width c with short | large
    · exact exists_partner_repair_of_bounded_opposite_pairs (piece c) pieceSimple pieceFree 2 short
    · have branch := multipleLaterPartnerCount_mul_le_mass_of_long_common (t := 7)
        (piece c) pieceFree (by decide) large
      obtain ⟨kept, sub, unique, mass⟩ :=
        exists_local_opposite_partner_sublists_of_branching_count (piece c) pieceSimple
      exact ⟨kept, sub, unique, by omega⟩
  choose pieces sub unique mass using localRepair
  have original (c : C) (i : Fin p) : (pieces c i).Sublist (rows i) :=
    (sub c i).trans List.filter_sublist
  have inside (c : C) (i : Fin p) (x : V) (on : x ∈ pieces c i) : block i x = c := by
    have here := (sub c i).subset on
    simpa only [piece, oppositeBlockRows, List.mem_filter, decide_eq_true_eq] using
      (List.mem_filter.mp here).2
  obtain ⟨kept, keptSub, partnerUnique, retained⟩ :=
    merge_blockwise_opposite_repairs rows simple block closed pieces original inside unique
  refine ⟨kept, keptSub, partnerUnique, ?_⟩
  have charge := sum_le_sum (fun c (_ : c ∈ (univ : Finset C)) => mass c)
  rw [← mul_sum, ← mul_sum, sum_oppositeBlockRows_mass rows simple block, ← retained] at charge
  exact charge

theorem regularization_list_frozen_half_five_of_short_or_long_blocks {n p : ℕ} {C : Type*}
    [Fintype C] (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 3) ∨
      (∀ a ∈ orderedOppositePairs piece, 8 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_nine_sixteenths_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, unique, mass⟩ :=
    exists_four_sevenths_partner_repair_of_short_or_long_blocks rows simple freeThree block closed width
  exact ⟨kept, sub, unique, by omega⟩

/-- The combined blockwise overlap and forest budget gives a literal witness. -/
theorem regularization_literal_frozen_half_five_of_oppositeQuartetBlocks_with_forest {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : 9 * (∑ i, (rows i).length) ≤
      16 * (∑ c, oppositePartnerRepairBoundWithForest (oppositeBlockRows rows (oppositeQuartetBlock rows) c))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 1000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_oppositeQuartetBlocks_with_forest rows
        (fun i => (valid i).2) free hn hp dense long paid)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- The short-or-long block criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_short_or_long_blocks {n p : ℕ} {C : Type*}
    [Fintype C] (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 3) ∨
      (∀ a ∈ orderedOppositePairs piece, 8 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 1000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 1000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_short_or_long_blocks rows
        (fun i => (valid i).2) free hn hp dense long block closed width)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
