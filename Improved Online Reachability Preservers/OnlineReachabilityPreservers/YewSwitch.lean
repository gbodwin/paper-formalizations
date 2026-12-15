import OnlineReachabilityPreservers.YewBypass

/-! The ordered endpoints recover both members of a switched pair in an incidence packing. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {L : Type} {f : L → Corner rows} {a b c d : L}

theorem Packed.front (h : Packed f) (one : Unique rows)
    (x : (f a).x = (f c).x) (y : (f a).y = (f c).y) : a = c := by
  have i := same_row one (f a).xy (x.symm ▸ (f c).xy.1) (y.symm ▸ (f c).xy.2.1)
  exact h.eq (v := ((f a).i,(f a).x)) (by simp [marks]) (by rw [i,x]; simp [marks])

theorem Packed.back (h : Packed f) (one : Unique rows)
    (y : (f b).y = (f d).y) (z : (f b).z = (f d).z) : b = d := by
  have j := same_row one (f b).yz (y.symm ▸ (f d).yz.1) (z.symm ▸ (f d).yz.2.1)
  exact h.eq (v := ((f b).j,(f b).z)) (by simp [marks]) (by rw [j,z]; simp [marks])

theorem Packed.order (h : Packed f) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    (ab : a ≠ b) (cd : c ≠ d) (u : (f a).y = (f b).y) (v : (f c).y = (f d).y)
    (x : (f a).x = (f c).x) (z : (f b).z = (f d).z) :
    (f b).j ≤ (f d).j := by
  by_contra! lt
  have ka : (f a).k ≠ (f c).i := by
    intro e
    have ac : a = c := h.eq (v := ((f a).k,(f a).x)) (by simp [marks]) (by rw [e,x];simp [marks])
    subst c
    exact (f a).ik e.symm
  have yw : (f a).y ≠ (f c).y := by
    intro e
    have bd := h.back one (u.symm.trans (e.trans v)) z
    exact lt.ne (congrArg (fun l => (f l).j) bd.symm)
  exact (h.mix ab u).bypass one free ka (h.mix cd v).ib yw
    (by rw [x]; exact (f c).xy) (by rw [z]; exact (h.mix cd v).step) lt

theorem Packed.recover (h : Packed f) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    (ab : a ≠ b) (cd : c ≠ d) (u : (f a).y = (f b).y) (v : (f c).y = (f d).y)
    (x : (f a).x = (f c).x) (z : (f b).z = (f d).z) : a = c ∧ b = d := by
  have e := le_antisymm (h.order one free ab cd u v x z)
    (h.order one free cd ab v u x.symm z.symm)
  have bd : b = d := h.eq (v := ((f b).j,(f b).z)) (by simp [marks]) (by rw [e,z];simp [marks])
  subst d
  exact ⟨h.front one x (u.trans v.symm),rfl⟩

end OnlineReachabilityPreservers.Yew
