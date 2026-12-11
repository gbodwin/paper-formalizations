import OnlineReachabilityPreservers.HalfFiveLocalOppositeCliqueAudit
import OnlineReachabilityPreservers.HalfSixGroupedSpanDifference

namespace OnlineReachabilityPreservers.SourceAudit

/-- Padding one comparison of the reversal triangle gives it
span two while its paired comparison still has span one. -/
def groupedSlackTriangleRows : Fin 3 → List (Fin 7) :=
  ![[0,1,2,6,3],[1,0,4,5],[3,2,5,4]]

private abbrev oneGroup : Fin 3 → Fin 1 := fun _ => 0

theorem groupedSlackTriangleRows_simple :
    ∀ i, (groupedSlackTriangleRows i).Nodup := by
  decide +kernel

local instance (i : Fin 3) (x y : Fin 7) :
    Decidable (BeforeIn groupedSlackTriangleRows i x y) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 65536 in
private theorem groupedSlackTriangleRows_prefix_checked :
    ∀ (fuel river last : Fin 3) (x z y : Fin 7), last < river →
      BeforeIn groupedSlackTriangleRows river x y → BeforeIn groupedSlackTriangleRows last z y →
      rainbowSearch groupedSlackTriangleRows fuel.val
        ((List.finRange 3).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

theorem groupedSlackTriangleRows_halfFree (cutoff : ℕ) :
    HalfBridgeFree (BeforeIn groupedSlackTriangleRows) cutoff :=
  halfFree_of_no_earlier_last_rainbow_prefix groupedSlackTriangleRows groupedSlackTriangleRows_prefix_checked cutoff

local instance (L a b c d : ℕ) : Decidable (phaseShiftFitsSpanDifference L a b c d) := by
  unfold phaseShiftFitsSpanDifference
  split <;> infer_instance

set_option maxRecDepth 65536 in
theorem groupedSlackTriangleRows_zero_origins_within_slack :
    HalfSixShortOppositeStartsWithinSlack groupedSlackTriangleRows (fun _ => (0 : Fin 3)) oneGroup := by
  unfold HalfSixShortOppositeStartsWithinSlack HalfSixWithinGroupOppositePair
  decide +kernel

private theorem incompatibleTriangle :
    ∀ a b c : Fin 3, a.val = b.val → (2+b.val)%3 = (2+c.val)%3 →
      c.val = (2+a.val)%3 → False := by
  decide +kernel

/-- All three constraints are short, and aligning their starts
would force the same incompatible triangle of origin differences. -/
theorem groupedSlackTriangleRows_no_short_alignment :
    ¬ ∃ fixed : Fin 3 → Fin 3, HalfSixShortOppositeStartsAligned groupedSlackTriangleRows fixed oneGroup := by
  rintro ⟨fixed,aligned⟩
  have ab := aligned 0 1 0 1 (by unfold HalfSixWithinGroupOppositePair; decide) (by decide) (by decide)
  have bc := aligned 1 2 4 5 (by unfold HalfSixWithinGroupOppositePair; decide) (by decide) (by decide)
  have ca := aligned 2 0 3 2 (by unfold HalfSixWithinGroupOppositePair; decide) (by decide) (by decide)
  exact incompatibleTriangle (fixed 0) (fixed 1) (fixed 2)
    (by simpa [groupedSlackTriangleRows, Nat.mod_eq_of_lt (fixed 0).isLt, Nat.mod_eq_of_lt (fixed 1).isLt] using ab)
    bc (by simpa [groupedSlackTriangleRows, Nat.mod_eq_of_lt (fixed 2).isLt] using ca)

theorem groupedSlackTriangleRows_attains_rank_pair_minimum :
    halfSixGroupedRankPairDebit groupedSlackTriangleRows (fun _ => (0 : Fin 3)) oneGroup =
      halfSixGroupedSpanDifferenceDebit groupedSlackTriangleRows oneGroup 3 :=
  (halfSixGroupedRankPairDebit_eq_span_difference_iff_short_slack
    groupedSlackTriangleRows (fun _ => (0 : Fin 3)) oneGroup (by decide)).mpr
    groupedSlackTriangleRows_zero_origins_within_slack

end OnlineReachabilityPreservers.SourceAudit
