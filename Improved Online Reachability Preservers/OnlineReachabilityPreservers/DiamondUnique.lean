import OnlineReachabilityPreservers.DiamondTriangle
import OnlineReachabilityPreservers.DiamondLast

/-! Two robust steps determine their middle vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V}

def StrongStep (rows : I → List V) (i : I) (x y : V) : Prop :=
  Before rows i x y ∧ ExtendTurn rows 4 false i y x

theorem strong_middle (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (ij : i ≠ j) (ab : a ≠ b) (xy : StrongStep rows i x y) (yz : Before rows j y z)
    (xw : StrongStep rows a x w) (wz : Before rows b w z) : y = w := by
  by_contra yw
  have xz : x ≠ z := by
    rintro rfl
    exact listBefore_ne xy.1 (unique ij xy.1.1 yz.2.1 xy.1.2.1 yz.1)
  have ib : i ≠ b := by
    rintro rfl
    exact listBefore_ne xw.1 (unique ab.symm xy.1.1 xw.1.1 wz.1 xw.1.2.1)
  have ja : j ≠ a := by
    rintro rfl
    exact listBefore_ne xy.1 (unique ij xy.1.1 xw.1.1 xy.1.2.1 yz.1)
  by_cases ia : i = a
  · subst a
    rcases listBefore_total (paths := rows) (i := i) xy.1.2.1 xw.1.2.1 yw with h|h
    · have jb : j ≠ b := by
        rintro rfl
        exact yw (unique ij xy.1.2.1 yz.1 xw.1.2.1 wz.1)
      exact no_forward_triangle free ab ij.symm jb h wz yz xw.2 (.inr xy.1)
    have bj : b ≠ j := by
      rintro rfl
      exact yw (unique ab xy.1.2.1 yz.1 xw.1.2.1 wz.1)
    exact no_forward_triangle free ij ab.symm bj h yz wz xy.2 (.inr xw.1)
  by_cases jb : j = b
  · subst b
    rcases listBefore_total (paths := rows) (i := j) yz.1 wz.1 yw with h|h
    · exact no_forward_triangle free ij (Ne.symm ia) ab xy.1 h xw.1 xy.2 (.inl rfl)
    exact no_forward_triangle free ab ia ij xw.1 h xy.1 xw.2 (.inl rfl)
  rcases lt_or_gt_of_ne jb with lt|lt
  · exact diamond_last free ab (Ne.symm ia) ja.symm ib.symm ij xw.1 wz xy.1 yz xz (Ne.symm yw) xw.2 lt
  exact diamond_last free ij ia ib ja ab xy.1 yz xw.1 wz xz yw xy.2 lt

end OnlineReachabilityPreservers.Detour
