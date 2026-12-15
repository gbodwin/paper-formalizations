import OnlineReachabilityPreservers.ZinniaReturn

/-! Each ordered pair of endpoints determines at most one incoming incidence, across all triangle witnesses. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem recover {u v : Fin n} {t r : Corner rows} {b d : Fin p}
    (s : Step t u) (m : Mixed t b v) (q : Step r u) (f : Mixed r d v)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    b = d ∧ t.y = r.y ∧ t.i = r.i := by
  have bd := le_antisymm (le_of_not_gt (no_earlier s m q f one free))
    (le_of_not_gt (no_earlier q f s m one free))
  subst d
  have y := same_last s m q f one (five free)
  exact ⟨rfl,y,same_row one s.right q.right.1 (y.symm ▸ q.right.2.1)⟩

theorem once (e : Ends n) (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    (visits rows e).card ≤ 1 := by
  apply card_le_one.mpr
  intro q h r g
  obtain ⟨t,b,s,m,eq⟩ := (mem_filter.mp h).2
  obtain ⟨l,d,z,f,er⟩ := (mem_filter.mp g).2
  obtain ⟨_,y,i⟩ := recover s m z f one free
  exact eq.symm.trans ((Prod.ext i y).trans er)

end OnlineReachabilityPreservers.Zinnia
