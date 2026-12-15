import OnlineReachabilityPreservers.YewObstruction

/-! An incoming comparison can start anywhere in its triangle interval. The outgoing path is arbitrary outside two exclusions. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

structure Step (t : Corner rows) (u : Fin n) : Prop where
  left : t.x = u ∨ Before rows t.i t.x u
  right : Before rows t.i u t.y

variable {t : Corner rows} {u v w : Fin n} {a b d : Fin p}

theorem five (free : HalfBridgeFree (Before rows) 6) : HalfBridgeFree (Before rows) 5 :=
  fun {_} h => free (by omega)

theorem forward (s : Step t u) (m : Mixed t b v)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    (uv : Before rows d u v) : False := by
  have db : d ≠ b := fun e => m.ib (same_row one s.right (e ▸ uv.1) m.step.1)
  have di : d ≠ t.i := fun e => m.ib.symm (same_row one m.step t.xy.2.1 (e ▸ uv.2.1))
  have lt : d < b := lt_of_le_of_ne (le_of_not_gt fun l =>
    free (by decide) (threeListBridge m.ib di db s.right m.step uv) l) db
  rcases s.left with e|xu
  · exact m.no_forward one free (e.symm ▸ uv)
  exact m.bypass one free t.ik.symm di.symm (listBefore_ne s.right).symm xu uv lt

theorem same_last (s : Step t u) (m : Mixed t b v) {r : Corner rows}
    (q : Step r u) (f : Mixed r b v)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 5) : t.y = r.y := by
  by_contra ne
  rcases listBefore_total (paths := rows) (i := b) m.step.1 f.step.1 ne with e|e
  · exact forward s ⟨m.ib,m.jb,e⟩ one free q.right
  exact forward q ⟨f.ib,f.jb,e⟩ one free s.right

end OnlineReachabilityPreservers.Zinnia
