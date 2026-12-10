import OnlineReachabilityPreservers.HalfFiveForestSequentialBlocks
import OnlineReachabilityPreservers.HalfFiveSevenLabelCohorts

/-! Seven-label fitting using long-mean repairs from closed blocks or overlap credits. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Repair separately in closed blocks whose opposite overlaps are all
at most six labels or all at least seven. -/
theorem exists_seven_thirteenths_partner_repair_of_short_or_long_blocks {V C : Type*}
    [Fintype V] [LinearOrder V] [Fintype C] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 6) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      7 * (∑ i, (rows i).length) ≤ 13 * (∑ i, (kept i).length) := by
  let piece := oppositeBlockRows rows block
  let bound c := (7 * (∑ i, (piece c i).length) + 12) / 13
  have localRepair (c : C) : ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (piece c i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ bound c ≤ ∑ i, (kept i).length := by
    have pieceSimple (i : Fin p) : (piece c i).Nodup := List.filter_sublist.nodup (simple i)
    have pieceFree : HalfBridgeFree (Before (piece c)) 3 :=
      localOrderAdmissible_of_sublist (half := true) simple (fun _ => List.filter_sublist) free
    rcases width c with short | large
    · obtain ⟨kept, sub, unique, retained⟩ :=
        exists_partner_repair_of_bounded_opposite_pairs (piece c) pieceSimple pieceFree 5 short
      exact ⟨kept, sub, unique, by dsimp [bound]; omega⟩
    · have branch := multipleLaterPartnerCount_mul_le_mass_of_long_common (t := 6)
        (piece c) pieceFree (by decide) large
      obtain ⟨kept, sub, unique, retained⟩ :=
        exists_local_opposite_partner_sublists_of_branching_count (piece c) pieceSimple
      exact ⟨kept, sub, unique, by dsimp [bound]; omega⟩
  obtain ⟨kept, sub, unique, retained⟩ :=
    exists_opposite_partner_repair_of_blockwise_bounds rows simple block closed bound localRepair
  refine ⟨kept, sub, unique, ?_⟩
  have paid : 7 * (∑ i, (rows i).length) ≤ 13 * (∑ c, bound c) := by
    rw [← sum_oppositeBlockRows_mass rows simple block, mul_sum, mul_sum]
    exact sum_le_sum fun c _ => by dsimp [bound, piece]; omega
  exact paid.trans (Nat.mul_le_mul_left _ retained)

/-- The exact forest charge can also pay for the seven-thirteenths repair
without imposing a partition by overlap size. -/
theorem exists_seven_thirteenths_partner_repair_of_overlap_credit {V : Type*}
    [Fintype V] [LinearOrder V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks)
    (credit : 104 * oppositePairOverlapPotential (unmarkedOppositeRows rows marks) ≤
      99 * (∑ i, (rows i).length) + 39 * protectedIncidenceCount rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      7 * (∑ i, (rows i).length) ≤ 13 * (∑ i, (kept i).length) := by
  obtain ⟨kept, sub, _, unique, retained⟩ :=
    exists_partner_repair_with_protected_forest_and_initial_potential rows simple free marks matched
  exact ⟨kept, sub, unique, by omega⟩

/-- The seven-label cleaning uses an additional repair hypothesis only
when the original mean row length exceeds 72. -/
theorem regularization_list_frozen_half_five_of_seven_label_repair_for_long_mean {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (nonempty : ∀ i, rows i ≠ [])
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7)
    (repair : 72 * p < (∑ i, (rows i).length) →
      ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
        UniqueOppositePartnersAtVertices kept ∧ 7 * (∑ i, (rows i).length) ≤ 13 * (∑ i, (kept i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  rcases le_or_gt (∑ i, (rows i).length) (72 * p) with short | long
  · exact regularization_list_frozen_half_five_of_opposite_overlaps_le_seven_of_width rows simple
      nonempty free hn hp dense short bounded
  · exact regularization_list_frozen_half_five_of_seven_label_long_mean_repair rows simple free
      hn hp dense long.le bounded (repair long)

/-- Closed short or long overlap blocks suffice whenever a seven-label
input reaches the long-mean branch. -/
theorem regularization_list_frozen_half_five_of_seven_label_closed_blocks {n p : ℕ} {C : Type*}
    [Fintype C] (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (nonempty : ∀ i, rows i ≠ [])
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 6) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  exact regularization_list_frozen_half_five_of_seven_label_repair_for_long_mean rows simple nonempty
    free hn hp dense bounded (fun _ =>
      exists_seven_thirteenths_partner_repair_of_short_or_long_blocks rows simple freeThree block closed width)

/-- The seven-label block criterion under the distinct nonempty convention. -/
theorem regularization_literal_frozen_half_five_of_seven_label_closed_blocks {n p : ℕ} {C : Type*}
    [Fintype C] (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (bounded : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ 7)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 6) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun _ => regularization_list_frozen_half_five_of_seven_label_closed_blocks rows
        (fun i => (valid i).2) (fun i => (valid i).1) free hn hp dense bounded block closed width)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
