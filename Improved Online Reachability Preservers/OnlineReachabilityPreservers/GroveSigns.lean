import OnlineReachabilityPreservers.GrovePrices

/-! Orient a rooted forest independently of the order of the original path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Finset Equiv
variable {V : Type*} [Fintype V] [LinearOrder V]

def Rise (s : V → V → Bool) (f : Perm V) (x y : V) :=
  if s x y then f x < f y else f y < f x

theorem relaxed {P Q : Perm V → Prop} (cheap : Cheap P) (imp : ∀ f, P f → Q f) : Cheap Q := by
  classical
  unfold Cheap at *
  refine cheap.trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))
  intro f _
  by_cases p : P f
  · simp [p,imp f p]
  simp [p]

theorem fork (s : V → V → Bool) {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Cheap (fun f => Rise s f x y ∧ Rise s f x z) := by
  unfold Rise
  cases s x y <;> cases s x z
  · exact relaxed (three yz xy.symm xz.symm) (fun f h => ⟨h.1.trans h.2,h.2⟩)
  · exact three xy.symm yz xz
  · exact relaxed (three xz.symm yz.symm xy) (fun f h => ⟨h.2,h.1⟩)
  exact relaxed (three xy xz yz) (fun f h => ⟨h.1,h.1.trans h.2⟩)

theorem chain (s : V → V → Bool) {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Cheap (fun f => Rise s f x y ∧ Rise s f y z) := by
  unfold Rise
  cases s x y <;> cases s y z
  · exact relaxed (three yz.symm xz.symm xy.symm) (fun f h => ⟨h.2,h.1⟩)
  · exact relaxed (three xy.symm yz xz) (fun f h => ⟨h.1,h.1.trans h.2⟩)
  · exact relaxed (three xz xy yz.symm) (fun f h => ⟨h.1.trans h.2,h.2⟩)
  exact three xy xz yz

theorem pair (s : V → V → Bool) {x y : V} (xy : x ≠ y) :
    Cheap (fun f => Rise s f x y) := by
  unfold Rise
  cases s x y
  · exact two xy.symm
  exact two xy

end OnlineReachabilityPreservers.Detour.Grove
