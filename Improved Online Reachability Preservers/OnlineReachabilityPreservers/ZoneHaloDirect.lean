import OnlineReachabilityPreservers.ZoneHaloTrace

/-! Only the two-step entrance followed by a three-step return can revisit the direct path. The landing score excludes it. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

namespace Trace
variable (c : Trace rows kept)

theorem outside (i : ℕ) (hi : i < c.l) : c.r i ≠ c.R := by
  intro same
  have bound := c.short
  obtain ⟨lo,up⟩ := c.margin i hi same
  have ne : i+3 ≠ c.l := c.back i same
  have two : i = 2 := by omega
  subst i
  have size : c.l = 6 := by omega
  have step := c.step 2 hi
  rw [same] at step
  have off (j : ℕ) (a : j < 6) (d : j ≠ 2) : c.R ≠ c.r j := by
    intro e
    obtain ⟨lo',up'⟩ := c.margin j (by omega) e.symm
    have ng : j+3 ≠ c.l := c.back j e.symm
    omega
  apply c.barEarly 2 hi same
  · exact (c.earlyBound step.1 c.river.1 (c.step 0 (by omega)) (c.step 1 (by omega))
      (c.adj 0 (by omega)) (off 0 (by decide) (by decide)) (off 1 (by decide) (by decide))).trans
      c.river.2.2.le
  have last := c.old 5 (by omega)
  rw [show 5+1 = c.l by omega] at last
  have diff : c.v 3 ≠ c.v c.l := fun e => by
    have := c.inj (show 3 ≤ c.l by omega) le_rfl e
    omega
  exact score_ge c.river.2.1 (c.three (c.lift step).2.1 c.river.2.1 diff
    (c.old 3 (by omega)) (c.old 4 (by omega)) last (off _ (by decide) (by decide))
    (off _ (by decide) (by decide)) (off _ (by decide) (by decide))
    (c.adj 3 (by omega)) (c.skip 3 (by omega)) (c.adj 4 (by omega)) (c.last 5 (by omega)))

theorem localRise (i : ℕ) (hi : i+3 < c.l) (eq : c.r i = c.r (i+3)) :
    Before rows (c.r i) (c.v i) (c.v (i+3+1)) := by
  have f := c.old i (by omega)
  have l := c.old (i+3) hi
  rw [← eq] at l
  have diff : c.v (i+1) ≠ c.v (i+3) := fun e => by
    have := c.inj (show i+1 ≤ c.l by omega) hi.le e
    omega
  rcases listBefore_total (paths := rows) f.2.1 l.1 diff with rise|drop
  · exact ⟨f.1,l.2.1,f.2.2.trans (rise.2.2.trans l.2.2)⟩
  exact (c.triangle drop (c.old (i+1) (by omega)) (c.old (i+2) (by omega))
    (c.adj _ (by omega)) (c.skip _ (by omega)) (c.adj _ (by omega))).elim

end Trace

end OnlineReachabilityPreservers.SevenRanks
