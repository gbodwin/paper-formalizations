import GapClosed
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l : List P}

theorem moment (sys : Feasible true n p p T) :
    T*T ≤ n*(11*T+16*(p*p)) := by
  obtain ⟨_,_,_,_,_,_,_,o,D,g,rfl,rfl,rfl⟩ := sys
  obtain ⟨F⟩ := divide (A:=_) D (by omega : 0<Nat.log2 _+1) (by decide : 0<2)
    (Nat.le_of_lt Nat.lt_log2_self)
  have a := charges D o (uncap D g) F
  have b := bothWays D.nd o
  apply Nat.le_trans (sumCol D.nd D.vertices D.col)
  apply Nat.mul_le_mul_left
  omega

theorem radius (sys : Feasible true n p p T) {w : Nat} (cover : n*(p*p) ≤ w*w) :
    T ≤ 11*n+4*w := by
  apply Time.Nest.root
  apply Nat.le_trans (moment sys)
  calc
    _ = 11*n*T + 16*(n*(p*p)) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ 11*n*T + 16*(w*w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ cover) _
    _ = _ := by rw [show 16=4*4 by rfl]; ac_rfl

theorem window (sys : Feasible true n p p T) {C : Nat} (budget : p*p ≤ C*C*n) :
    T ≤ 11*n+4*(C*n) := by
  apply radius sys
  exact Nat.le_trans (Nat.mul_le_mul_left _ budget) (Nat.le_of_eq (by ac_rfl))

end Bridge.Clean.Hop.Gap
