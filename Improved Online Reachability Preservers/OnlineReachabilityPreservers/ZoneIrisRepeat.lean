import OnlineReachabilityPreservers.ZoneIrisExterior
import OnlineReachabilityPreservers.ZoneIrisSplice

/-! The exterior score forces a shortcut across every pair of appearances of the same competing path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

namespace Trace
variable (c : Trace rows kept)

theorem far {i j : ℕ} (wide : i+4 ≤ j) (hi : j < c.l) (same : c.r i = c.r j) :
    Before rows (c.r i) (c.v i) (c.v (j+1)) := by
  have limit := c.short
  have close : j ≤ i+5 := by
    by_contra! bad
    rw [show i = 0 by omega] at same
    exact c.ends (by omega : j+1 = c.l) same
  have start := c.step i (by omega)
  have first := c.lift start
  have last := c.old j hi
  rw [← same] at last
  have diff : c.v i ≠ c.v (j+1) := fun e => by
    have := c.inj (show i ≤ c.l by omega) hi e
    omega
  rcases listBefore_total (paths := rows) first.1 last.2.1 diff with rise|drop
  · exact rise
  exfalso
  have off (k) (lo : i+1 ≤ k) (up : k < j) : c.r k ≠ c.r i := by
    by_cases near : k ≤ i+2
    · exact (c.near lo (by omega) near).symm
    rw [same]
    exact c.near up hi (by omega)
  obtain ⟨l,_,r,nd,len,u⟩ := c.segment (show i+1 ≤ j by omega) hi.le
    (fun _ _ => c.distinct hi.le (by omega) first.2.1 last.1 off) (fun _ _ h => c.terminal (h.trans hi))
  exact c.barArc i j (by omega) hi same
    (c.arcBound start.2.1 last.1 r nd (c.avoid u off) (by omega))
    (last.2.2.le.trans (c.exterior wide hi same drop))

theorem shortcut {i j : ℕ} (le : i ≤ j) (hi : j < c.l) (same : c.r i = c.r j) :
    Before rows (c.r j) (c.v i) (c.v (j+1)) := by
  rcases le.eq_or_lt with rfl|lt
  · exact c.old _ hi
  rw [← same]
  rcases (show j ≤ i+2 ∨ j = i+3 ∨ i+4 ≤ j by omega) with near|rfl|far
  · exact (c.near lt hi near same).elim
  · exact c.localRise _ hi same
  exact c.far far hi same

end Trace

end OnlineReachabilityPreservers.EightRanks
