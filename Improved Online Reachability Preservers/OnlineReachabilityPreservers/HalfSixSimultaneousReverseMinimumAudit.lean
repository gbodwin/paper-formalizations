import OnlineReachabilityPreservers.HalfFiveLocalOppositeCliqueAudit
import OnlineReachabilityPreservers.HalfSixAlignedGroupReversePhases

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Classical

/-- Two source incidences impose incompatible alignments on the
same two rows of the target group. -/
def simultaneousReverseMinimumRows : Fin 4 → List (Fin 7) :=
  ![[0,2,6],[1,3,4],[2,0,3,1],[4,1,5,6,0]]

private abbrev fixture := simultaneousReverseMinimumRows
private abbrev group : Fin 4 → Fin 2 := ![0,0,1,1]

local instance (i : Fin 4) (x y : Fin 7) : Decidable (BeforeIn fixture i x y) := by
  unfold BeforeIn
  infer_instance

theorem simultaneousReverseMinimumRows_simple : ∀ i, (fixture i).Nodup := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem prefix_checked :
    ∀ (fuel river last : Fin 4) (x z y : Fin 7), last < river →
      BeforeIn fixture river x y → BeforeIn fixture last z y →
      rainbowSearch fixture fuel.val
        ((List.finRange 4).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

theorem simultaneousReverseMinimumRows_halfFree (cutoff : ℕ) :
    HalfBridgeFree (BeforeIn fixture) cutoff :=
  halfFree_of_no_earlier_last_rainbow_prefix fixture prefix_checked cutoff

private def candidate (i : Fin 4) (x : Fin 7) (j : Fin 4) (y : Fin 7) : Prop :=
  ((fixture i).idxOf x+1)/2 ≠ ((fixture i).idxOf y+1)/2 ∧
    BeforeIn fixture i x y ∧ BeforeIn fixture j y x

local instance (i : Fin 4) (x : Fin 7) (j : Fin 4) (y : Fin 7) :
    Decidable (candidate i x j y) := by
  unfold candidate
  infer_instance

private theorem selected_rank (origin : Fin 4 → Fin 2) (i j : Fin 4) (x y : Fin 7)
    (source : origin i = 0) (eligible : ∀ z, candidate i x j z ↔ z = y) :
    halfSixClosestReversePredecessor fixture origin i x 1 j = some ((fixture j).idxOf y) := by
  apply halfSixClosestReversePredecessor_eq_some_of_unique_candidate
  intro z
  simpa [source,candidate] using eligible z


private theorem target_rows (i : Fin 4) (source : i = 0 ∨ i = 1) :
    (univ.filter fun j : Fin 4 => j ≠ i ∧ group j = 1) = {2,3} := by
  rcases source with rfl | rfl <;> decide +kernel

private theorem group_count_first (origin : Fin 4 → Fin 2) (source : origin 0 = 0) :
    (halfSixGroupReverseSurvivalPhases fixture origin group 0 0 1 1).card =
      (comparisonSurvivalPhaseResidues 2 (origin 2).val (1+(origin 2).val) ∪
        comparisonSurvivalPhaseResidues 2 (3+(origin 3).val) (4+(origin 3).val)).card := by
  have first := selected_rank origin 0 2 0 2 source (by decide +kernel)
  have second := selected_rank origin 0 3 0 6 source (by decide +kernel)
  unfold halfSixGroupReverseSurvivalPhases
  rw [target_rows _ (Or.inl rfl),biUnion_insert,singleton_biUnion,first,second]
  change #((comparisonSurvivalPhaseResidues 2 (0+(origin 2).val) (1+(origin 2).val)) ∪
    comparisonSurvivalPhaseResidues 2 (3+(origin 3).val) (4+(origin 3).val)) = _
  rw [Nat.zero_add]

private theorem group_count_second (origin : Fin 4 → Fin 2) (source : origin 1 = 0) :
    (halfSixGroupReverseSurvivalPhases fixture origin group 1 1 1 1).card =
      (comparisonSurvivalPhaseResidues 2 (2+(origin 2).val) (3+(origin 2).val) ∪
        comparisonSurvivalPhaseResidues 2 (origin 3).val (1+(origin 3).val)).card := by
  have first := selected_rank origin 1 2 1 3 source (by decide +kernel)
  have second := selected_rank origin 1 3 1 4 source (by decide +kernel)
  unfold halfSixGroupReverseSurvivalPhases
  rw [target_rows _ (Or.inr rfl),biUnion_insert,singleton_biUnion,first,second]
  change #((comparisonSurvivalPhaseResidues 2 (2+(origin 2).val) (3+(origin 2).val)) ∪
    comparisonSurvivalPhaseResidues 2 (0+(origin 3).val) (1+(origin 3).val)) = _
  rw [Nat.zero_add]

private theorem first_card (a b : Fin 2) :
    (comparisonSurvivalPhaseResidues 2 a.val (1+a.val) ∪
      comparisonSurvivalPhaseResidues 2 (3+b.val) (4+b.val)).card = (if a = b then 2 else 1) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem second_card (a b : Fin 2) :
    (comparisonSurvivalPhaseResidues 2 (2+a.val) (3+a.val) ∪
      comparisonSurvivalPhaseResidues 2 b.val (1+b.val)).card = (if a = b then 1 else 2) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- Fix the two source origins at zero and the phase at one. Each
survival union attains size one for a different relative choice of
the two target origins. The two counts always sum to three. -/
theorem simultaneousReverseMinimumRows_union_counts (origin : Fin 4 → Fin 2)
    (first : origin 0 = 0) (second : origin 1 = 0) :
    (halfSixGroupReverseSurvivalPhases fixture origin group 0 0 1 1).card =
        (if origin 2 = origin 3 then 2 else 1) ∧
      (halfSixGroupReverseSurvivalPhases fixture origin group 1 1 1 1).card =
        (if origin 2 = origin 3 then 1 else 2) := by
  rw [group_count_first origin first,group_count_second origin second,first_card,second_card]
  exact ⟨rfl,rfl⟩

theorem simultaneousReverseMinimumRows_incompatible (origin : Fin 4 → Fin 2)
    (first : origin 0 = 0) (second : origin 1 = 0) :
    ¬ ((halfSixGroupReverseSurvivalPhases fixture origin group 0 0 1 1).card = 1 ∧
      (halfSixGroupReverseSurvivalPhases fixture origin group 1 1 1 1).card = 1) := by
  obtain ⟨a,b⟩ := simultaneousReverseMinimumRows_union_counts origin first second
  rw [a,b]
  by_cases same : origin 2 = origin 3 <;> simp [same]

end OnlineReachabilityPreservers.SourceAudit
