import OnlineReachabilityPreservers.HalfSixMixedBound
import OnlineReachabilityPreservers.FullSixOpenTurnAudit
import OnlineReachabilityPreservers.HalfFiveLocalOppositeCliqueAudit

/-! The nine-cell bound is sharp. A different family shows that the
minimum-return obstruction need not cause a mixed pair. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SourceAudit
open IncidenceSample Finset

def nineCellRows : Fin 4 → List (Fin 4) := ![[0,1],[0,2],[1,2,3],[3,0]]

local instance nineCellDecidableBefore (rows : Fin 4 → List (Fin 4)) (i x y : Fin 4) :
    Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2000 in
private theorem nineCellSearch :
    ∀ (fuel river last : Fin 4) (x z y : Fin 4), last < river →
      BeforeIn nineCellRows river x y → BeforeIn nineCellRows last z y →
      rainbowSearch nineCellRows fuel.val
        ((List.finRange 4).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

set_option synthInstance.maxSize 3000 in
set_option maxRecDepth 4096 in
theorem nineCellRows_sharp :
    (∀ k, HalfBridgeFree (BeforeIn nineCellRows) k) ∧
    LinearRows nineCellRows ∧ ∃ e ∈ mixedSets nineCellRows, e.card = 9 := by
  let b : Bridge (BeforeIn nineCellRows) 1 :=
    threeListBridge (paths := nineCellRows) (a := 0) (b := 2) (r := 1) (x := 0) (y := 1) (z := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let t := DirectedRowTriangle.ofSteps (paths := nineCellRows) (a := 0) (b := 2) (c := 3)
    (x := 0) (y := 1) (z := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨halfFree_of_no_earlier_last_rainbow_prefix nineCellRows nineCellSearch,
    by
      change ∀ i j x y : Fin 4, i ≠ j → x ∈ nineCellRows i → x ∈ nineCellRows j →
        y ∈ nineCellRows i → y ∈ nineCellRows j → x = y
      decide, cells b t,?_,?_⟩
  · classical
    exact mem_filter.mpr ⟨mem_univ _,b,t,0,.inr (.inr ⟨0,rfl⟩),rfl⟩
  unfold b t
  decide +kernel

theorem sixTurnRows_no_mixed_sets :
    mixedSets (removeOppositeIntersections sixTurnRows) = ∅ := by
  classical
  have nd : ∀ i, (sixTurnRows i).Nodup := by decide
  have safe := removeOppositeIntersections_fullFree nd sixTurnRows_fullFree
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨b,_⟩ := (mem_filter.mp he).2
  exact (safe (show 1+2 ≤ 6 by decide)).false b

end OnlineReachabilityPreservers.SourceAudit
