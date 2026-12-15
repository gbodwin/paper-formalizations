import OnlineReachabilityPreservers.ZoneHaloDirect

/-! A three-step gap leaves exactly one exterior comparison. The triangle score excludes a backwards overlap. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

namespace Trace
variable (c : Trace rows kept)

theorem far (i : ℕ) (hi : i+4 < c.l) (same : c.r i = c.r (i+4)) :
    Before rows (c.r i) (c.v i) (c.v (i+4+1)) := by
  have limit := c.short
  have start := c.step i (by omega)
  have first := c.lift start
  have last := c.old (i+4) hi
  rw [← same] at last
  have diff : c.v i ≠ c.v (i+4+1) := fun e => by
    have := c.inj (show i ≤ c.l by omega) hi e
    omega
  rcases listBefore_total (paths := rows) first.1 last.2.1 diff with rise|drop
  · exact rise
  exfalso
  apply c.barArc i (i+4) (by omega) hi same
  · have pc : c.r i ≠ c.r (i+3) := by
      rw [same]
      exact (c.adj (i+3) hi).symm
    exact c.arcBound start.2.1 last.1 (c.step (i+1) (by omega))
      (c.step (i+2) (by omega)) (c.step (i+3) (by omega))
      (c.adj _ (by omega)) (c.skip _ (by omega)) (c.adj _ (by omega))
      (c.adj _ (by omega)) (c.skip _ (by omega)) pc
  apply last.2.2.le.trans
  suffices ∃ l, Arc rows (c.r i) (c.v i) (c.v (i+4+1)) l by
    obtain ⟨l,h⟩ := this
    exact score_ge drop.1 h
  by_cases front : i = 0
  · subst i
    have length : c.l = 6 := by
      by_contra bad
      rw [show 0+4+1 = c.l by omega] at last
      exact c.notOn c.first.symm c.river first.1 last.2.1
    have final := c.old 5 (by omega)
    rw [show 5+1 = c.l by omega] at final
    have ne : c.r 0 ≠ c.r 5 := by rw [same]; exact c.adj 4 (by omega)
    have lt := c.last 5 (by omega)
    exact ⟨_,drop,c.r 5,c.R,_,rfl,ne,c.first,lt.ne,.inl ⟨final,c.river,lt⟩⟩
  have id : i = 1 := by omega
  subst i
  have lt : c.r 1 < c.R := by rw [same]; exact c.last _ (by omega)
  have edge := c.river
  rw [show c.l = 1+4+1 by omega] at edge
  exact ⟨_,drop,c.R,c.r 0,_,rfl,lt.ne,(c.adj 0 (by omega)).symm,c.first.symm,
    .inr ⟨edge,c.old 0 (by omega),lt⟩⟩

theorem shortcut {i j : ℕ} (le : i ≤ j) (hi : j < c.l) (same : c.r i = c.r j) :
    Before rows (c.r j) (c.v i) (c.v (j+1)) := by
  have limit := c.short
  rcases (show j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 ∨
      (i = 0 ∧ j+1 = c.l) by omega) with rfl|rfl|rfl|rfl|rfl|⟨rfl,tail⟩
  · exact c.old _ hi
  · exact (c.adj _ hi same).elim
  · exact (c.skip _ hi same).elim
  · rw [← same];exact c.localRise _ hi same
  · rw [← same];exact c.far _ hi same
  have last := c.old j hi
  rw [tail,← same] at last
  exact (c.notOn c.first.symm c.river (c.old 0 (by omega)).1 last.2.1).elim

end Trace

end OnlineReachabilityPreservers.SevenRanks
