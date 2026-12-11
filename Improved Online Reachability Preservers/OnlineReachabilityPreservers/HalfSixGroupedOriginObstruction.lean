import OnlineReachabilityPreservers.HalfSixGroupedOriginAlignment
import OnlineReachabilityPreservers.FrozenBoundaryCases

namespace OnlineReachabilityPreservers.SourceAudit

/-- Each two rows share one comparison and its reverse. -/
def groupedReversalTriangleRows : Fin 3 → List (Fin 6) :=
  ![[0,1,2,3],[1,0,4,5],[3,2,5,4]]

theorem groupedReversalTriangleRows_simple :
    ∀ i, (groupedReversalTriangleRows i).Nodup := by
  decide +kernel

private instance (i : Fin 3) (x y : Fin 6) : Decidable (BeforeIn groupedReversalTriangleRows i x y) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 65536 in
private theorem noEarlierParallel : ∀ (river final : Fin 3) (x y : Fin 6), final < river →
    BeforeIn groupedReversalTriangleRows river x y → BeforeIn groupedReversalTriangleRows final x y → False := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem noEarlierDetour : ∀ (river first final : Fin 3) (x y z : Fin 6),
    first ≠ river → first ≠ final → final < river →
    BeforeIn groupedReversalTriangleRows river x z →
    BeforeIn groupedReversalTriangleRows first x y → BeforeIn groupedReversalTriangleRows final y z → False := by
  decide +kernel

/-- The three rows exclude half-bridges of every size. -/
theorem groupedReversalTriangleRows_halfFree (k : ℕ) :
    HalfBridgeFree (BeforeIn groupedReversalTriangleRows) k := by
  intro m _ bridge early
  have small := bridge_size_le_both_budgets bridge
  change m+2≤3 at small
  have cases : m = 0 ∨ m = 1 := by omega
  rcases cases with rfl | rfl
  · exact noEarlierParallel _ _ _ _ early bridge.riverStep (bridge.arcStep 0)
  · exact noEarlierDetour _ _ _ _ _ _ (bridge.river_ne_arc 0).symm
      (fun eq => (by decide : (0 : Fin 2) ≠ 1) (bridge.distinctArcs eq)) early
      bridge.riverStep (bridge.arcStep 0) (bridge.arcStep 1)

/-- Every directed row pair imposes one starting-residue difference. -/
def groupedReversalTriangleWeights : Fin 3 → Fin 3 → Fin 3 :=
  ![![0,0,2],![0,0,0],![1,0,0]]

set_option maxRecDepth 65536 in
theorem groupedReversalTriangleRows_consistent_pairs :
    ∀ (i j : Fin 3) (x y : Fin 6), i ≠ j →
      BeforeIn groupedReversalTriangleRows i x y → BeforeIn groupedReversalTriangleRows j y x →
      (groupedReversalTriangleRows i).idxOf y-(groupedReversalTriangleRows i).idxOf x = 1 ∧
        (groupedReversalTriangleRows j).idxOf x-(groupedReversalTriangleRows j).idxOf y = 1 ∧
        ((groupedReversalTriangleRows i).idxOf x+3-(groupedReversalTriangleRows j).idxOf y)%3 =
          (groupedReversalTriangleWeights i j).val := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Every pair of distinct rows gives a reversal. -/
theorem groupedReversalTriangleRows_each_pair_reverses :
    ∀ (i j : Fin 3), i ≠ j → ∃ (x y : Fin 6),
      BeforeIn groupedReversalTriangleRows i x y ∧ BeforeIn groupedReversalTriangleRows j y x := by
  decide +kernel

/-- The three required differences around the directed triangle sum
to one modulo three. -/
theorem groupedReversalTriangleWeights_cycle :
    groupedReversalTriangleWeights 0 1+groupedReversalTriangleWeights 1 2+
      groupedReversalTriangleWeights 2 0 = (1 : Fin 3) := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem incompatibleTriangle :
    ∀ a b c : Fin 3, (0+a.val)%3 = (0+b.val)%3 → (2+b.val)%3 = (2+c.val)%3 →
      (0+c.val)%3 = (2+a.val)%3 → False := by
  decide +kernel

/-- Putting all three rows in one group has no aligned origins at
width three, even though each row pair imposes a consistent difference. -/
theorem groupedReversalTriangleRows_no_aligned_origins :
    ¬ ∃ fixed : Fin 3 → Fin 3,
      HalfSixGroupedOppositeStartsAligned groupedReversalTriangleRows fixed (fun _ => (0 : Fin 1)) := by
  rintro ⟨fixed,aligned⟩
  have ab := (aligned 0 1 0 1 (by unfold HalfSixWithinGroupOppositePair; decide)).1
  have bc := (aligned 1 2 4 5 (by unfold HalfSixWithinGroupOppositePair; decide)).1
  have ca := (aligned 2 0 3 2 (by unfold HalfSixWithinGroupOppositePair; decide)).1
  exact incompatibleTriangle (fixed 0) (fixed 1) (fixed 2) ab bc ca

private theorem groupedReversalTriangle_degree (v : Fin 6) :
    (occurrences (fun i => (groupedReversalTriangleRows i).toFinset) v).card = 2 := by
  fin_cases v <;> decide +kernel

private theorem groupedReversalTriangle_length (i : Fin 3) : (groupedReversalTriangleRows i).length = 4 := by
  fin_cases i <;> decide +kernel

/-- The same family already meets all four output-average caps. -/
theorem groupedReversalTriangleRows_output_caps :
    listOutputAverageCaps groupedReversalTriangleRows := by
  apply listOutputAverageCaps_of_widths groupedReversalTriangleRows groupedReversalTriangleRows_simple 2 4
  · intro v
    rw [groupedReversalTriangle_degree v]
    norm_num
  · intro i
    rw [groupedReversalTriangle_length i]
    norm_num

end OnlineReachabilityPreservers.SourceAudit
