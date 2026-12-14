import OnlineReachabilityPreservers.ZShiftDegree

/-! The pruning cost depends on the target cutoff k. The room
between k and 2k−2 suffices for every entrance used in degree splitting. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
open Finset Comparison RowBand FixedReturn TerminalCut Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p k K g : ℕ} {paths : Family n p}

def expense (k g : ℕ) := 5 * (((4*g)^2)^g * (4*(k+1)) * 5)

theorem limit (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) K)
    (hn : 0 < n) (dense : n ≤ mass paths) (pg : 0 < g)
    (prune : g*(g+1)+1 ≤ K) (size : 6 ≤ k) (fit : k ≤ 2*g+6) (vol : 2*k-2 ≤ K) :
    UpperDegree paths k (expense k g) := by
  obtain ⟨core,sub,share,safe⟩ :=
    eliminate_half_cycles paths ss pg (fun _ le => free (le.trans prune))
  apply upper_degree (C := ((4*g)^2)^g * (4*(k+1)) * 5) hn dense
  · exact fun _ pd => budgeted (t := k) ss sub share free safe fit (by omega)
      (by omega) (by omega) (by omega) pg pd
  exact Nat.le_mul_of_pos_left _ (by decide : 0 < 3)

end OnlineReachabilityPreservers.ShiftWidth
