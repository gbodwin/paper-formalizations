import OnlineReachabilityPreservers.ZoneIrisSegment
import OnlineReachabilityPreservers.ZoneIrisEntry

/-! A repeated direct path would have a short entrance, followed by a return on three or four distinct paths. The landing scores separate its pieces. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

namespace Trace
variable (c : Trace rows kept)

theorem window (i : ℕ) (hi : i < c.l) (same : c.r i = c.R) :
    2 ≤ i ∧ i+4 ≤ c.l := by
  obtain ⟨a,b⟩ := c.margin i hi same
  have : i+3 ≠ c.l := c.back i same
  omega

theorem outside (i : ℕ) (hi : i < c.l) : c.r i ≠ c.R := by
  intro same
  have lim := c.short
  obtain ⟨lo,up⟩ := c.window i hi same
  have step := c.step i hi
  rw [same] at step
  have v := c.lift step
  have off (j : ℕ) (hj : j < c.l) (d : j ≠ i) : c.r j ≠ c.R := by
    intro eq
    obtain ⟨low,high⟩ := c.window j hj eq
    rcases (show j+1 = i ∨ i+1 = j by omega) with e|e
    · exact c.adj j (by omega) (by rw [e,same,eq])
    exact c.adj i (by omega) (by rw [e,same,eq])
  have left : ∀ j, 0 ≤ j → j < i → c.r j ≠ c.R := fun j _ h => off j (by omega) h.ne
  have right : ∀ j, i+1 ≤ j → j < c.l → c.r j ≠ c.R := fun j l h => off j h (by omega)
  apply c.barEarly i hi same
  · let G (_ : Fin p) (z : Fin n) := ∀ w, Before rows c.R w (c.v i) → z ≠ w
    have ok (j : ℕ) (_ : 0 ≤ j) (hj : j < i) : G (c.r j) (c.v (j+1)) := by
      rintro w hit rfl
      rcases (show j = 0 ∨ j+1 = i ∨ j+2 = i by omega) with rfl|e|e
      · exact c.notOn c.first (c.old 0 (by omega)) c.river.1 hit.1
      · exact listBefore_ne hit (by rw [e])
      have f := c.old (j+1) (by omega)
      rw [show j+1+1 = i by omega] at f
      exact c.notOn (off _ (by omega) (by omega)) f hit.1 v.1
    obtain ⟨l,g,r,nd,len,u⟩ := c.segment (Nat.zero_le i) hi.le
      (fun _ _ => c.distinct hi.le (by omega) c.river.1 v.1 left) ok
    refine (c.earlyBound step.1 c.river.1 r nd (c.avoid u left) (by omega) ?_).trans c.river.2.2.le
    intro z zx
    exact g.mono (fun _ _ _ h => h) (fun _ _ f eq => (f z zx eq).elim)
  obtain ⟨l,g,_,nd,len,u⟩ := c.segment (show i+1 ≤ c.l by omega) le_rfl
    (fun _ _ => c.distinct le_rfl (by omega) v.2.1 c.river.2.1 right) (fun _ _ h => c.terminal h)
  refine c.returning v.2.1 c.river.2.1 ?_ g nd (c.avoid u right) (by omega)
  intro eq
  have := c.inj hi le_rfl eq
  omega

end Trace

end OnlineReachabilityPreservers.EightRanks
