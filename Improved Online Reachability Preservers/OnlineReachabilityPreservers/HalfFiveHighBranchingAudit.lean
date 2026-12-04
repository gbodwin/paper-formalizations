import OnlineReachabilityPreservers.HalfFivePartnerForestGroups
import OnlineReachabilityPreservers.RainbowListSearch

/-! A kernel-checked input where the global branching count exceeds the
quarter-mass guard but the degree-based count is zero. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

namespace SourceAudit

/-- A long forward row and the reversals of its consecutive pairs. -/
def highBranchingAuditRows : Fin 9 → List (Fin 9) :=
  ![[0,1,2,3,4,5,6,7,8],[1,0],[2,1],[3,2],[4,3],[5,4],[6,5],[7,6],[8,7]]

private instance decidableAuditBefore {I V : Type*} [DecidableEq V] (rows : I → List V)
    (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

section AuditDecisions
local instance (i : Fin 9) (a : Fin 9) :
    Decidable (MultipleLaterOppositePartners highBranchingAuditRows i a) := by
  unfold MultipleLaterOppositePartners LaterOppositeAtVertex OppositeAtVertex
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem highBranchingAudit_search : ∀ (fuel row : Fin 9) (x y : Fin 9),
    Before highBranchingAuditRows row x y →
    rainbowSearch highBranchingAuditRows fuel.val
      ((List.finRange 9).filter (fun i => decide (i ≠ row))) x y = false := by
  decide +kernel

theorem highBranchingAudit_fullFree (cutoff : ℕ) : BridgeFree (Before highBranchingAuditRows) cutoff :=
  fun d _ => isEmpty_bridge_of_rainbowSearch highBranchingAuditRows highBranchingAudit_search d

private theorem highBranchingAudit_table :
    ∀ (i a : Fin 9), MultipleLaterOppositePartners highBranchingAuditRows i a ↔
      i=0 ∧ 0<a.val ∧ a.val<8 := by
  decide +kernel

theorem highBranchingAudit_globalCount : multipleLaterPartnerCount highBranchingAuditRows = 7 := by
  classical
  unfold multipleLaterPartnerCount
  simp only [highBranchingAudit_table]
  decide +kernel

end AuditDecisions

theorem highBranchingAudit_highCount : highDegreeBranchingCount highBranchingAuditRows 11 = 0 := by
  classical
  unfold highDegreeBranchingCount
  apply sum_eq_zero
  intro i _
  rw [Finset.card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro x on
  have high : 11 < (occurrences (fun j => (highBranchingAuditRows j).toFinset) x).card :=
    (mem_filter.mp on).2.1
  have fit : (occurrences (fun j => (highBranchingAuditRows j).toFinset) x).card ≤ 9 :=
    (card_le_card (subset_univ _)).trans_eq (Fintype.card_fin 9)
  omega

theorem highBranchingAudit_mass_width :
    (∑ i, (highBranchingAuditRows i).length) = 25 ∧
      4*(∑ i, (highBranchingAuditRows i).length)/9 = 11 ∧
      (∀ i, (highBranchingAuditRows i).length ≤ 11) := by
  decide +kernel

end SourceAudit

end OnlineReachabilityPreservers
