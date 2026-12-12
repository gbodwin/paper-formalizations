import OnlineReachabilityPreservers.FullSevenSynchronizedCenter
import OnlineReachabilityPreservers.RainbowListSearch
import OnlineReachabilityPreservers.FullSevenRetainedWalk

/-! The common-corner hypothesis must be checked after any preliminary deletion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SourceAudit

local instance {I : Type*} (rows : I → List (Fin 3))
    (i : I) (x y : Fin 3) : Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

def centerRows : Fin 3 → List (Fin 3) := ![[0,2,1],[1,2],[2,0]]

private theorem centerRows_search : ∀ (fuel row x y : Fin 3),
    BeforeIn centerRows row x y →
    rainbowSearch centerRows fuel.val ((List.finRange 3).filter (fun i => decide (i ≠ row))) x y = false := by
  decide +kernel

theorem centerRows_fullFree (cutoff : ℕ) : BridgeFree (BeforeIn centerRows) cutoff :=
  fun d _ => isEmpty_bridge_of_rainbowSearch centerRows centerRows_search d

theorem centerRows_has_center : DirectedTrianglesHaveCommonCorner centerRows := by
  unfold DirectedTrianglesHaveCommonCorner
  decide +kernel

theorem centerRows_erasure_opens :
    ¬ DirectedTrianglesHaveCommonCorner (erasePieceIncidences centerRows {(0,2)}) := by
  intro h
  have step {i x y} (old : BeforeIn centerRows i x y)
      (keep : (i,x) ∉ ({(0,2)} : Finset (Fin 3 × Fin 3)) ∧
        (i,y) ∉ ({(0,2)} : Finset (Fin 3 × Fin 3))) :
      BeforeIn (erasePieceIncidences centerRows {(0,2)}) i x y :=
    (before_erase_iff_surviving_endpoints (pieces := centerRows) (j := i)
      ((by decide : ∀ j, (centerRows j).Nodup) i)).mpr ⟨old,keep⟩
  have fail := h (P := 0) (Q := 1) (T := 2) (x := 0) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) (step (by decide) (by decide))
    (step (by decide) (by decide)) (step (by decide) (by decide))
  simp only [mem_erasePieceIncidences] at fail
  rcases fail with h|h|h
  · exact h.2 (by decide)
  · exact (by decide : 0 ∉ centerRows 1) h.1
  exact (by decide : 1 ∉ centerRows 2) h.1

end OnlineReachabilityPreservers.SourceAudit
