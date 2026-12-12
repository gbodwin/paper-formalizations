import OnlineReachabilityPreservers.DetourHalfFrozen
import Mathlib.GroupTheory.Perm.Basic

/-! A single uniform vertex order for all rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Finset Equiv
variable {V : Type*} [Fintype V] [LinearOrder V]

def good (x y z : V) : ℕ :=
  ∑ f : Perm V, if f x < f y ∧ f y < f z then 1 else 0

theorem swap_left {x y z : V} (xz : x ≠ z) (yz : y ≠ z) :
    good x y z = good y x z := by
  have hz := swap_apply_of_ne_of_ne xz.symm yz.symm
  exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ (fun f => by
    simp [Perm.mul_apply,hz])

theorem swap_right {x y z : V} (xy : x ≠ y) (xz : x ≠ z) :
    good x y z = good x z y := by
  have hx := swap_apply_of_ne_of_ne xy xz
  exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap y z)) _ _ (fun f => by
    simp [Perm.mul_apply,hx])

theorem six {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Fintype.card (Perm V) = 6*good x y z := by
  have sum : Fintype.card (Perm V) = good x y z + good x z y + good y x z +
      good y z x + good z x y + good z y x := by
    unfold good
    simp only [← sum_add_distrib]
    symm
    apply (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro f _
    rcases lt_or_gt_of_ne (f.injective.ne xy) with a|a <;>
      rcases lt_or_gt_of_ne (f.injective.ne xz) with b|b <;>
      rcases lt_or_gt_of_ne (f.injective.ne yz) with c|c <;>
      simp only [a,b,c,a.not_gt,b.not_gt,c.not_gt] <;> first | decide | order
  have a := swap_left xz yz
  have b := swap_right xy xz
  have c := swap_right xy.symm yz
  have d := swap_left xy yz.symm
  have e := swap_right xz.symm yz.symm
  omega

end OnlineReachabilityPreservers.Detour.Grove
