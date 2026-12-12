import OnlineReachabilityPreservers.GroveOrder

/-! Delete at most one center per group of two vertices processed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Finset Equiv
variable {V : Type*} [Fintype V] [LinearOrder V]

def Cheap (P : Perm V → Prop) : Prop := by
  classical
  exact Fintype.card (Perm V) ≤ 6*∑ f : Perm V, if P f then 1 else 0

theorem three {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Cheap (fun f => f x < f y ∧ f y < f z) := by
  unfold Cheap
  refine (six xy xz yz).le.trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))
  intro f _
  by_cases h : f x < f y ∧ f y < f z <;> simp [h]

theorem two {x y : V} (xy : x ≠ y) : Cheap (fun f => f x < f y) := by
  let a (x y : V) := ∑ f : Perm V, if f x < f y then 1 else 0
  have flip : a x y = a y x :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ (fun f => by simp [Perm.mul_apply])
  have sum : Fintype.card (Perm V) = a x y + a y x := by
    unfold a
    rw [← sum_add_distrib]
    symm
    apply (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro f _
    rcases lt_or_gt_of_ne (f.injective.ne xy) with h|h <;> simp [h,h.not_gt]
  have b : Fintype.card (Perm V) ≤ 6*a x y := by omega
  unfold Cheap
  refine b.trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))
  intro f _
  by_cases h : f x < f y <;> simp [h]

theorem price {P : Perm V → Prop} (ok : Cheap P) (c : V) :
    ∃ F : Perm V → Finset V, (∀ f, c ∉ F f → P f) ∧
      6*(∑ f, (F f).card) ≤ 5*Fintype.card (Perm V) := by
  classical
  let F (f) := if P f then (∅ : Finset V) else {c}
  refine ⟨F,fun f e => by by_contra h; simp [F,h] at e,?_⟩
  have both : (∑ f, (F f).card) + (∑ f, if P f then 1 else 0) = Fintype.card (Perm V) := by
    rw [← sum_add_distrib]
    apply (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro f _
    by_cases h : P f <;> simp [F,h]
  unfold Cheap at ok
  omega

end OnlineReachabilityPreservers.Detour.Grove
