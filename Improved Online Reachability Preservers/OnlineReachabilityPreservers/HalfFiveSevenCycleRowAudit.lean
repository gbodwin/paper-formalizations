import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import OnlineReachabilityPreservers.HalfFiveLocalOppositeCliqueAudit

/-! A residual seven-cycle in a genuinely half-five-free family. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- One ascending row and the seven reversals of its cyclic neighbors. -/
def sevenCycleRows : Fin 8 → List (Fin 7) :=
  ![[1,0],[2,1],[3,2],[4,3],[5,4],[6,5],[0,1,2,3,4,5,6],[6,0]]

private abbrev center : Fin 8 := 6

local instance {V I : Type*} [DecidableEq V] (paths : I → List V)
    (i : I) (x y : V) : Decidable (BeforeIn paths i x y) := by
  unfold BeforeIn
  infer_instance

local instance (x : Fin 7) (i j : Fin 8) : Decidable (OppositeAtVertex sevenCycleRows x i j) := by
  unfold OppositeAtVertex
  infer_instance

local instance (i : Fin 8) (x y : Fin 7) :
    Decidable ((rowOppositeGraph sevenCycleRows i).Adj x y) := by
  change Decidable (∃ j : Fin 8, _)
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem sevenCycleRows_prefix_checked :
    ∀ (fuel : Fin 4) (river last : Fin 8) (x z y : Fin 7), last < river →
      BeforeIn sevenCycleRows river x y → BeforeIn sevenCycleRows last z y →
      rainbowSearch sevenCycleRows fuel.val
        ((List.finRange 8).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

theorem sevenCycleRows_halfFree : HalfBridgeFree (BeforeIn sevenCycleRows) 5 :=
  halfFree_of_no_earlier_last_rainbow_prefix_through sevenCycleRows 5 sevenCycleRows_prefix_checked

private theorem sevenCycleRows_center_has_two_partners :
    ∀ x : Fin 7, ∃ a b, a ≠ b ∧ OppositeAtVertex sevenCycleRows x center a ∧
      OppositeAtVertex sevenCycleRows x center b := by
  decide +kernel

private theorem sevenCycleRows_marked_center_none (x : Fin 7) :
    markReciprocalOppositeCohorts sevenCycleRows center x = none := by
  have coherent := markedOppositeCohorts_markReciprocalOppositeCohorts sevenCycleRows
  let marks := markReciprocalOppositeCohorts sevenCycleRows
  change marks center x = none
  cases fixed : marks center x with
  | none => rfl
  | some partner =>
    change markReciprocalOppositeCohorts sevenCycleRows center x = some partner at fixed
    have forces {j : Fin 8} (port : OppositeAtVertex sevenCycleRows x center j) : partner = j := by
      obtain ⟨y,left | right⟩ := port
      · rcases coherent left.1 left.2 with ⟨noneX,_,_,_⟩ | ⟨yes,_,_,_⟩
        · rw [fixed] at noneX
          contradiction
        · rw [fixed] at yes
          exact Option.some.inj yes
      · rcases coherent right.2 right.1 with ⟨_,noneX,_,_⟩ | ⟨_,yes,_,_⟩
        · rw [fixed] at noneX
          contradiction
        · rw [fixed] at yes
          exact Option.some.inj yes
    obtain ⟨a,b,apart,portA,portB⟩ := sevenCycleRows_center_has_two_partners x
    exact (apart ((forces portA).symm.trans (forces portB))).elim

private theorem sevenCycleRows_raw_center :
    ∀ x y : Fin 7, (rowOppositeGraph sevenCycleRows center).Adj x y ↔
      (SimpleGraph.cycleGraph 7).Adj x y := by
  decide +kernel

/-- The automatic reciprocal marking leaves the seven-cycle intact. -/
theorem sevenCycleRows_residual_center :
    unmarkedRowOppositeGraph sevenCycleRows (markReciprocalOppositeCohorts sevenCycleRows) center =
      SimpleGraph.cycleGraph 7 := by
  ext x y
  change (rowOppositeGraph sevenCycleRows center).Adj x y ∧
    markReciprocalOppositeCohorts sevenCycleRows center x = none ∧
    markReciprocalOppositeCohorts sevenCycleRows center y = none ↔ _
  simp [sevenCycleRows_marked_center_none,sevenCycleRows_raw_center]

/-- All row opposite graphs in the example have maximum degree two. -/
theorem sevenCycleRows_degreeTwo :
    ∀ (i : Fin 8) (x : Fin 7), (rowOppositeGraph sevenCycleRows i).degree x ≤ 2 := by
  decide +kernel

/-- A half-five instance can retain a seven-cycle after reciprocal marking. -/
theorem sevenCycleRows_residual_cycle :
    ∃ walk : (unmarkedRowOppositeGraph sevenCycleRows
      (markReciprocalOppositeCohorts sevenCycleRows) center).Walk 0 0,
      walk.IsCycle ∧ walk.length = 7 := by
  rw [sevenCycleRows_residual_center]
  exact ⟨SimpleGraph.cycleGraph.cycle 4, SimpleGraph.cycleGraph.isCycle_cycle, by simp⟩

/-- No selection respecting the original central adjacency in this instance
can give the three-fifths target within that row alone. -/
theorem sevenCycleRows_center_dissociation_card (chosen : Finset (Fin 7))
    (degreeOne : HasAtMostOneNeighbor
      (unmarkedRowOppositeGraph sevenCycleRows (markReciprocalOppositeCohorts sevenCycleRows) center).Adj chosen) :
    chosen.card ≤ 4 := by
  rw [sevenCycleRows_residual_center] at degreeOne
  have exactBound : ∀ s : Finset (Fin 7),
      HasAtMostOneNeighbor (SimpleGraph.cycleGraph 7).Adj s → s.card ≤ 4 := by
    unfold HasAtMostOneNeighbor
    decide +kernel
  exact exactBound chosen degreeOne

end OnlineReachabilityPreservers.SourceAudit
