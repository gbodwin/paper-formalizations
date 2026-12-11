import OnlineReachabilityPreservers.RegularBudgetCells
import OnlineReachabilityPreservers.RepeatedRegularPaths

/-! Cutoff-three comparison on budget grids from disjoint regular copies. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Disjoint copies of a regular full-three family increase the grid
step without changing vertex degrees or row lengths. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_copied_regular_budget_cells
    {n p length total step count : ℕ}
    (stepPos : 0 < step) (countPos : 0 < count)
    (lengthLarge : 40 ≤ length) (totalLarge : 40 ≤ total)
    (near : count*step ≤ 4*(length*total))
    (nFit : length*(count*step) ≤ n) (nCell : n < (length+1)*(count*step))
    (pFit : total*(count*step) ≤ p) (pCell : p < (total+1)*(count*step))
    (rows : Fin (total*step) → List (Fin (length*step))) (distinct : Function.Injective rows)
    (valid : ∀ i, (rows i).Nodup ∧ (rows i).length = length)
    (free : BridgeFree (Before rows) 3)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = total) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ copied : Fin (total*(count*step)) → List (Fin (length*(count*step))), Function.Injective copied ∧
        (∀ i, (copied i).Nodup ∧ (copied i).length = length) ∧
        BridgeFree (Before copied) 3 ∧
        (∀ v, (occurrences (fun i => (copied i).toFinset) v).card = total) ∧
        (∑ i, (copied i).length) = length*total*(count*step) ∧
        (∑ i, (copied i).length) ≤ M ∧ M ≤ 4*(∑ i, (copied i).length) ∧ frozenListCaps n p M copied := by
  have present (i) : rows i ≠ [] ∧ (rows i).Nodup :=
    ⟨List.length_pos_iff.mp (by rw [(valid i).2]; omega), (valid i).1⟩
  have seed : ∃ copied : Fin (count*(total*step)) → List (Fin (count*(length*step))),
      Function.Injective copied ∧ (∀ i, (copied i).Nodup ∧ (copied i).length = length) ∧
      BridgeFree (Before copied) 3 ∧
      ∀ v, (occurrences (fun i => (copied i).toFinset) v).card = total := by
    obtain ⟨unique, simple, allowed, lengths, exactDegree⟩ :=
      disjointRectangularPathCopies_regular rows distinct present free
        (fun i => (valid i).2) degrees count
    exact ⟨disjointRectangularPathCopies rows count, unique,
      fun i => ⟨(simple i).2, lengths i⟩, allowed, exactDegree⟩
  rw [show count*(total*step) = total*(count*step) by ring,
    show count*(length*step) = length*(count*step) by ring] at seed
  obtain ⟨copied, unique, simple, allowed, exactDegree⟩ := seed
  exact localOrderDistinctExtremal_frozen_full_three_in_regular_budget_cells (Nat.mul_pos countPos stepPos)
    lengthLarge totalLarge near nFit nCell pFit pCell copied unique simple allowed exactDegree

end OnlineReachabilityPreservers
