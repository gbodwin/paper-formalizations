import OnlineReachabilityPreservers.RegularBudgetCells
import OnlineReachabilityPreservers.DisjointUnionRegularity

/-! Use two compatible regular families to obtain a combined budget step. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Disjoint union of two full-three families with the same length and
degree gives a regular family on the sum of their budget steps. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_combined_regular_budget_cells
    {n p length total leftStep rightStep : ℕ}
    (stepPos : 0 < leftStep+rightStep) (lengthLarge : 40 ≤ length) (totalLarge : 40 ≤ total)
    (near : leftStep+rightStep ≤ 4*(length*total))
    (nFit : length*(leftStep+rightStep) ≤ n) (nCell : n < (length+1)*(leftStep+rightStep))
    (pFit : total*(leftStep+rightStep) ≤ p) (pCell : p < (total+1)*(leftStep+rightStep))
    (left : Fin (total*leftStep) → List (Fin (length*leftStep)))
    (right : Fin (total*rightStep) → List (Fin (length*rightStep)))
    (distinctL : Function.Injective left) (distinctR : Function.Injective right)
    (validL : ∀ i, (left i).Nodup ∧ (left i).length = length)
    (validR : ∀ i, (right i).Nodup ∧ (right i).length = length)
    (freeL : BridgeFree (Before left) 3) (freeR : BridgeFree (Before right) 3)
    (degreeL : ∀ v, (occurrences (fun i => (left i).toFinset) v).card = total)
    (degreeR : ∀ v, (occurrences (fun i => (right i).toFinset) v).card = total) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ combined : Fin (total*(leftStep+rightStep)) → List (Fin (length*(leftStep+rightStep))), Function.Injective combined ∧
        (∀ i, (combined i).Nodup ∧ (combined i).length = length) ∧
        BridgeFree (Before combined) 3 ∧
        (∀ v, (occurrences (fun i => (combined i).toFinset) v).card = total) ∧
        (∑ i, (combined i).length) = length*total*(leftStep+rightStep) ∧
        (∑ i, (combined i).length) ≤ M ∧ M ≤ 4*(∑ i, (combined i).length) ∧ frozenListCaps n p M combined := by
  have presentL (i) : left i ≠ [] ∧ (left i).Nodup :=
    ⟨List.length_pos_iff.mp (by rw [(validL i).2]; omega), (validL i).1⟩
  have presentR (i) : right i ≠ [] ∧ (right i).Nodup :=
    ⟨List.length_pos_iff.mp (by rw [(validR i).2]; omega), (validR i).1⟩
  have seed : ∃ combined : Fin (total*leftStep+total*rightStep) →
      List (Fin (length*leftStep+length*rightStep)), Function.Injective combined ∧
      (∀ i, (combined i).Nodup ∧ (combined i).length = length) ∧
      BridgeFree (Before combined) 3 ∧
      ∀ v, (occurrences (fun i => (combined i).toFinset) v).card = total :=
    ⟨finSumListRows left right, finSumListRows_regular left right distinctL distinctR presentL presentR
      freeL freeR (fun i => (validL i).2) (fun i => (validR i).2) degreeL degreeR⟩
  rw [← Nat.mul_add, ← Nat.mul_add] at seed
  obtain ⟨combined, distinct, valid, free, degrees⟩ := seed
  exact localOrderDistinctExtremal_frozen_full_three_in_regular_budget_cells stepPos
    lengthLarge totalLarge near nFit nCell pFit pCell combined distinct valid free degrees

end OnlineReachabilityPreservers
