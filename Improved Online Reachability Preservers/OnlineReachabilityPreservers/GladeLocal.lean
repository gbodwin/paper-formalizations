import OnlineReachabilityPreservers.GladeCost

/-! The exact probability that a common source precedes both targets is
one third. A path of two edges needs only the one-sixth guarantee. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset Equiv Grove
variable {V : Type*} [Fintype V] [LinearOrder V] {x y z : V}

theorem single (xy : x ≠ y) : Pays {(x,y)} 12 := by
  apply event x (by simp) (fun f => f x < f y) (by simp)
  let a (u v : V) := ∑ f : Perm V, if f u < f v then 1 else 0
  have flip : a x y = a y x :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ (fun f => by simp [Perm.mul_apply])
  have sum : Fintype.card (Perm V) = a x y + a y x := by
    unfold a
    rw [← sum_add_distrib]
    symm
    apply (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro f _
    rcases lt_or_gt_of_ne (f.injective.ne xy) with h|h <;> simp [h,h.not_gt]
  change 24*_ ≤ 12*_ + 24*a x y
  omega

theorem source (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Pays {(x,y),(x,z)} 16 := by
  apply event x (by simp) (fun f => f x < f y ∧ f x < f z) (by simp)
  have eq : (∑ f : Perm V, if f x < f y ∧ f x < f z then 1 else 0) =
      good x y z + good x z y := by
    unfold good
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    rcases lt_or_gt_of_ne (f.injective.ne xy) with a|a <;>
      rcases lt_or_gt_of_ne (f.injective.ne xz) with b|b <;>
      rcases lt_or_gt_of_ne (f.injective.ne yz) with c|c <;>
      simp only [a,b,c,a.not_gt,b.not_gt,c.not_gt] <;> first | decide | order
  rw [eq,← Grove.swap_right xy xz]
  have := six xy xz yz
  omega

theorem double {a b : V} (xy : x ≠ y) (ab : a ≠ b)
    (diff : (x,y) ≠ (a,b)) (touch : a = y ∨ b = y) (opposite : a = y → b ≠ x) :
    Pays {(x,y),(a,b)} 20 := by
  rcases touch with rfl|rfl
  · apply event a (by simp) (fun f => f x < f a ∧ f a < f b) (by simp)
    have := six xy (opposite rfl).symm ab
    unfold good at this
    omega
  have xa : x ≠ a := by rintro rfl; exact diff rfl
  refine event b (by simp) (fun f => f x < f a ∧ f a < f b) ?_ ?_
  · intro f hit e on
    simp only [mem_insert,mem_singleton] at on
    rcases on with rfl|rfl
    · exact hit.1.trans hit.2
    exact hit.2
  have := six xa xy ab
  unfold good at this
  omega

end OnlineReachabilityPreservers.Detour.Glade
