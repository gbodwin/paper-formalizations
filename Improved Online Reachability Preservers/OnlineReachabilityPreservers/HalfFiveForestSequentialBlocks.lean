import OnlineReachabilityPreservers.HalfFiveBlockInitialPotential
import OnlineReachabilityPreservers.HalfFiveSequentialFitting

/-! Combine the forest repair with exact overlap charges before sequential fitting. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Restore the protected incidences after combining the forest and
excess repairs on the unmarked rows. -/
theorem exists_partner_repair_with_protected_forest_and_initial_potential
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3)
    (marks : Fin p → V → Option (Fin p)) (matched : MarkedOppositeCohorts rows marks) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marks i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      20 * (∑ i, (rows i).length) + 3 * protectedIncidenceCount rows marks ≤
        23 * (∑ i, (kept i).length) + 8 * oppositePairOverlapPotential (unmarkedOppositeRows rows marks) := by
  let residual := unmarkedOppositeRows rows marks
  have sub (i : Fin p) : (residual i).Sublist (rows i) := List.filter_sublist
  obtain ⟨small, smallSub, unique, mass⟩ := exists_partner_repair_with_forest_and_overlap_credit residual
    (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
  obtain ⟨kept, keptSub, marked, retainedUnique, original, retained⟩ :=
    merge_compatible_opposite_repair rows simple marks matched small smallSub unique
  dsimp only [residual] at mass
  exact ⟨kept, keptSub, marked, retainedUnique, by omega⟩

/-- The exact forest estimate can strengthen the three initial-charge
estimates available on each block. -/
noncomputable def oppositePartnerRepairBoundWithForestCredit (rows : Fin p → List V) : ℕ :=
  let marks := maximalCompatibleOppositeMarks rows
  let M := ∑ i, (rows i).length
  let P := protectedIncidenceCount rows marks
  let F := oppositePairOverlapPotential (unmarkedOppositeRows rows marks)
  max (oppositePartnerRepairBoundWithInitialPotential rows) ((20 * M + 3 * P - 8 * F + 22) / 23)

/-- Choose the strongest guaranteed repair separately on each quartet block. -/
theorem exists_partner_repair_of_oppositeQuartetBlocks_with_forest_credit
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ c, oppositePartnerRepairBoundWithForestCredit
        (oppositeBlockRows rows (oppositeQuartetBlock rows) c)) ≤ ∑ i, (kept i).length := by
  apply exists_opposite_partner_repair_of_blockwise_bounds rows simple _ (oppositeQuartetBlocks_closed rows) _
  intro c
  let block := oppositeBlockRows rows (oppositeQuartetBlock rows) c
  have sub (i : Fin p) : (block i).Sublist (rows i) := List.filter_sublist
  have simpleBlock (i : Fin p) : (block i).Nodup := (sub i).nodup (simple i)
  have freeBlock := localOrderAdmissible_of_sublist (half := true) simple sub free
  let marks := maximalCompatibleOppositeMarks block
  change ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (block i)) ∧
    UniqueOppositePartnersAtVertices kept ∧ oppositePartnerRepairBoundWithForestCredit block ≤ ∑ i, (kept i).length
  unfold oppositePartnerRepairBoundWithForestCredit
  apply exists_partner_repair_of_max block
  · exact exists_partner_repair_at_bound_with_initial_potential block simpleBlock
  · obtain ⟨kept, keptSub, _, unique, mass⟩ :=
      exists_partner_repair_with_protected_forest_and_initial_potential block simpleBlock freeBlock
        marks (maximalCompatibleOppositeMarks_compatible block)
    dsimp only [marks] at mass
    exact ⟨kept, keptSub, unique, by omega⟩

/-- The rounded forest estimate for the whole system is at most the
sum of the locally chosen estimates for any closed partition. -/
theorem oppositePartnerRepairBoundWithForestCredit_le_sum_blocks
    {C : Type*} [Fintype C] (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block) :
    oppositePartnerRepairBoundWithForestCredit rows ≤
      ∑ c, oppositePartnerRepairBoundWithForestCredit (oppositeBlockRows rows block c) := by
  let pieces := oppositeBlockRows rows block
  let M (rs : Fin p → List V) := ∑ i, (rs i).length
  let P (rs : Fin p → List V) := protectedIncidenceCount rs (maximalCompatibleOppositeMarks rs)
  let F (rs : Fin p → List V) :=
    oppositePairOverlapPotential (unmarkedOppositeRows rs (maximalCompatibleOppositeMarks rs))
  let B := oppositePartnerRepairBoundWithForestCredit (p := p) (V := V)
  have freeTwo : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
  have mSum : ∑ c, M (pieces c) = M rows := sum_oppositeBlockRows_mass rows simple block
  have pSum : ∑ c, P (pieces c) = P rows := sum_protectedOppositeBlockMass rows simple block closed
  have fSum : ∑ c, F (pieces c) = F rows :=
    sum_unmarkedOppositeBlockRows_overlapPotential rows simple freeTwo block closed
  have forest (rs : Fin p → List V) : 20 * M rs + 3 * P rs ≤ 23 * B rs + 8 * F rs := by
    have bounds : (20 * M rs + 3 * P rs - 8 * F rs + 22) / 23 ≤ B rs := le_max_right _ _
    omega
  change max (oppositePartnerRepairBoundWithInitialPotential rows)
    ((20 * M rows + 3 * P rows - 8 * F rows + 22) / 23) ≤ ∑ c, B (pieces c)
  refine max_le ?_ ?_
  · exact (oppositePartnerRepairBoundWithInitialPotential_le_sum_blocks rows simple free block closed).trans
      (sum_le_sum fun c _ => le_max_left _ _)
  · have ledger : 20 * M rows + 3 * P rows ≤ 23 * (∑ c, B (pieces c)) + 8 * F rows := by
      rw [← mSum, ← pSum, ← fSum, mul_sum, mul_sum, mul_sum, mul_sum]
      simp_rw [← sum_add_distrib]
      exact sum_le_sum fun c _ => forest (pieces c)
    omega

/-- A whole-system bound on the actual charge is sufficient for the
blockwise fitting criterion. -/
theorem sequential_forest_blocks_paid_of_overlap_charge (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3)
    (paid : let marks := maximalCompatibleOppositeMarks rows
      488 * oppositePairOverlapPotential (unmarkedOppositeRows rows marks) ≤
        438 * (∑ i, (rows i).length) + 183 * protectedIncidenceCount rows marks) :
    34 * (∑ i, (rows i).length) ≤
      61 * (∑ c, oppositePartnerRepairBoundWithForestCredit
        (oppositeBlockRows rows (oppositeQuartetBlock rows) c)) := by
  let marks := maximalCompatibleOppositeMarks rows
  let M := ∑ i, (rows i).length
  let P := protectedIncidenceCount rows marks
  let F := oppositePairOverlapPotential (unmarkedOppositeRows rows marks)
  have localBound : (20 * M + 3 * P - 8 * F + 22) / 23 ≤ oppositePartnerRepairBoundWithForestCredit rows :=
    le_max_right _ _
  have globalBound : 34 * M ≤ 61 * oppositePartnerRepairBoundWithForestCredit rows := by
    change 488 * F ≤ 438 * M + 183 * P at paid
    omega
  exact globalBound.trans (Nat.mul_le_mul_left _
    (oppositePartnerRepairBoundWithForestCredit_le_sum_blocks rows simple free _ (oppositeQuartetBlocks_closed rows)))

/-- The blockwise estimates pay the path-first fitting budget for
opposite overlaps of any length. -/
theorem regularization_list_frozen_half_five_of_sequential_forest_blocks {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (paid : 34 * (∑ i, (rows i).length) ≤
      61 * (∑ c, oppositePartnerRepairBoundWithForestCredit (oppositeBlockRows rows (oppositeQuartetBlock rows) c))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_sequential_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, unique, mass⟩ := exists_partner_repair_of_oppositeQuartetBlocks_with_forest_credit rows simple freeThree
  exact ⟨kept, sub, unique, paid.trans (Nat.mul_le_mul_left _ mass)⟩

/-- The blockwise forest criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_sequential_forest_blocks {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (paid : 34 * (∑ i, (rows i).length) ≤
      61 * (∑ c, oppositePartnerRepairBoundWithForestCredit (oppositeBlockRows rows (oppositeQuartetBlock rows) c))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_sequential_forest_blocks
        rows (fun i => (valid i).2) free hn hp dense long paid)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
