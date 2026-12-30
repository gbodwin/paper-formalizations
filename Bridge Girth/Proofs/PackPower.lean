import PackSlope
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

private theorem bump {m y : Nat} (e : m ≤ 6144*y) (p : 0<y) : m+1+1 ≤ 8192*y := by omega
private theorem addTwo (m y : Nat) : m*(y+1)+2*y ≤ (m+2)*(y+1) := by
  rw [Nat.add_mul]; omega

theorem poly (j : Nat) : allowance (2*(j+1)) ≤ 2^20*(j+1)^3 := by
  let x := j+1
  have px : 0<x := by unfold x; omega
  have b := Nat.mul_le_mul (show 1024*(2*x) ≤ 2048*x by omega) (show 2*x+1≤3*x by omega)
  rw [show 2048*x*(3*x)=6144*x^2 by rw [Nat.pow_two,show 6144=2048*3 by decide]; ac_rfl] at b
  have pw : 0<x^2 := Nat.pow_pos px
  have r : rounds (2*x)+1 ≤ 8192*x^2 := bump b pw
  have l := Nat.mul_le_mul (show 8*(2*x)+4+2≤32*x by omega) r
  change allowance (2*x) ≤ 2^20*x^3
  unfold allowance
  apply Nat.le_trans _ (Nat.le_trans l _)
  · exact addTwo _ _
  rw [show 32*x*(8192*x^2)=(32*8192)*x^3 by rw [Nat.pow_succ x 2]; ac_rfl]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem step (c x z : Nat) (e : (x+1)^9 ≤ 2*x^9) (b : (c*x^3)^3 ≤ z) :
    (c*(x+1)^3)^3 ≤ z*2 := by
  rw [Nat.mul_pow,← Nat.pow_mul] at b ⊢
  change c^3*(x+1)^9 ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  rw [Nat.mul_left_comm _ 2]
  exact Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.le_of_eq (Nat.mul_comm _ _))

theorem grows {j : Nat} (h : 128≤j) : (2^20*(j+1)^3)^3 ≤ 2^j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  induction a with
  | zero => decide
  | succ a ih =>
    let x := 128+a+1
    have v := Nat.pow_le_pow_left (show 16*(x+1) ≤ 17*x by unfold x;omega) 9
    rw [Nat.mul_pow,Nat.mul_pow] at v
    have t := Nat.le_trans v (Nat.mul_le_mul_right (x^9) (show 17^9 ≤ 16^9*2 by decide))
    rw [Nat.mul_assoc (16^9)] at t
    have u := Nat.le_of_mul_le_mul_left t (by decide : 0<16^9)
    rw [← Nat.add_assoc 128 a 1,Nat.pow_succ 2 (128+a)]
    exact step _ _ _ u (by apply ih; omega)

end Bridge.Clean.Hop.Packing
