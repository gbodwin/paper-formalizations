import PackPair
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

theorem meet {u v : Nat → Palette P → Nat}
    (nd : ps.Nodup) (left : Arm ps d h T L u) (right : Arm ps d h T L v)
    (time : 1024*h*(h+1) < L) (rate : 2*L ≤ d) :
    ∃ a b, Apart a b ∧ T < 2*u 0 a ∧ T < 2*v 0 b := by
  cases d with
  | zero => omega
  | succ d =>
    apply Classical.byContradiction
    intro no
    let o : Palette P := fun _ => False
    have stop : ∀ a b, Apart a b → 1 ≤ failed u T a + failed v T b := by
      intro a b ab
      by_cases x : T < 2*u 0 a
      · have y : 2*v 0 b ≤ T := Nat.le_of_not_gt (fun z => no ⟨a,b,ab,x,z⟩)
        simp [failed,flag,y,Nat.not_le.mpr x]
      unfold failed flag; split <;> split <;> omega
    have e := Nat.mul_le_mul_left (L*2^h) (paired nd rate stop o o
      (fun _ m => False.elim m) (by simp [o]))
    have l := duration left L (Nat.le_refl _) o
    have r := duration right L (Nat.le_refl _) o
    have z := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right time
      (Nat.pow_pos (by decide : 0<2) (n:=h)))
      (show 0<((d+1)^ps.length)^L from Nat.pow_pos (Nat.pow_pos (by omega)))
    rw [show 1024*h*(h+1)*2^h=2*limit h by
      unfold limit; rw [show 1024=2*512 by decide]; ac_rfl,
      Nat.mul_left_comm, Nat.mul_comm _ (L*2^h)] at z
    rw [Nat.mul_add] at e
    omega

end Bridge.Clean.Hop.Packing
