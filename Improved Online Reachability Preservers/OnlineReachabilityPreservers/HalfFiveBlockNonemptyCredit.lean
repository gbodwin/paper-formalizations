import OnlineReachabilityPreservers.HalfFiveCanonicalOppositeBlocks

/-! Use the number of live unmarked rows separately in each opposite block. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Compare the previous block estimate with the live-row excess bound. -/
noncomputable def oppositePartnerRepairBoundWithNonemptyCredit (rows : Fin p → List V) : ℕ :=
  let marks := maximalCompatibleOppositeMarks rows
  let M := ∑ i, (rows i).length
  let P := protectedIncidenceCount rows marks
  let T := unmarkedNonemptyRowCount rows marks
  let E := oppositePairOverlapExcess (unmarkedOppositeRows rows marks)
  max (oppositePartnerRepairBound rows) ((6*M+4*P+3*T-E+9)/10)

theorem exists_partner_repair_at_bound_with_nonempty_credit (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      oppositePartnerRepairBoundWithNonemptyCredit rows ≤ ∑ i, (kept i).length := by
  let marks := maximalCompatibleOppositeMarks rows
  let credit := (6*(∑ i, (rows i).length)+4*protectedIncidenceCount rows marks+
    3*unmarkedNonemptyRowCount rows marks-oppositePairOverlapExcess (unmarkedOppositeRows rows marks)+9)/10
  change ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ max (oppositePartnerRepairBound rows) credit ≤ ∑ i, (kept i).length
  rcases le_total credit (oppositePartnerRepairBound rows) with old | new
  · rw [max_eq_left old]
    exact exists_partner_repair_at_bound rows simple free
  · rw [max_eq_right new]
    obtain ⟨kept,sub,_,unique,mass⟩ :=
      exists_partner_repair_with_unmarked_overlap_nonempty_credit rows simple free marks
        (maximalCompatibleOppositeMarks_compatible rows)
    refine ⟨kept,sub,unique,?_⟩
    dsimp only [credit]
    omega

/-- Apply the live-row credit before summing the canonical blocks. -/
theorem exists_partner_repair_of_oppositeQuartetBlocks_with_nonempty_credit (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ c, oppositePartnerRepairBoundWithNonemptyCredit (oppositeBlockRows rows (oppositeQuartetBlock rows) c)) ≤
        ∑ i, (kept i).length := by
  apply exists_opposite_partner_repair_of_blockwise_bounds rows simple _ (oppositeQuartetBlocks_closed rows) _
  intro c
  let pieces := oppositeBlockRows rows (oppositeQuartetBlock rows) c
  exact exists_partner_repair_at_bound_with_nonempty_credit pieces (fun i => List.filter_sublist.nodup (simple i))
    (localOrderAdmissible_of_sublist (half := true) simple (fun _ => List.filter_sublist) free)

/-- Credit live rows separately in each block before applying the original caps. -/
theorem regularization_list_frozen_half_five_of_oppositeQuartetBlocks_with_nonempty_credit {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 119*(∑ i, (rows i).length) ≤
      200*(∑ c, oppositePartnerRepairBoundWithNonemptyCredit (oppositeBlockRows rows (oppositeQuartetBlock rows) c)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  obtain ⟨kept,sub,unique,mass⟩ := exists_partner_repair_of_oppositeQuartetBlocks_with_nonempty_credit rows simple
    (fun _ h => free (h.trans (by decide)))
  exact ⟨kept,sub,unique,paid.trans (Nat.mul_le_mul_left _ mass)⟩

/-- The blockwise budget with live-row credit also gives a literal witness. -/
theorem regularization_literal_frozen_half_five_of_oppositeQuartetBlocks_with_nonempty_credit {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (paid : 119*(∑ i, (rows i).length) ≤
      200*(∑ c, oppositePartnerRepairBoundWithNonemptyCredit (oppositeBlockRows rows (oppositeQuartetBlock rows) c)))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_oppositeQuartetBlocks_with_nonempty_credit
        rows (fun i => (valid i).2) free paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

end OnlineReachabilityPreservers
