import ProductLayers
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}
open Hop Hop.Core Distance Distance.Online
variable {d n J T q m v B l : Nat}

def chargeGoal (N t : Nat) := N*t/33554432

theorem margin (pn : 0<n) (nv : n≤32*v) (qn : q≤n) (pd : 4^16≤d)
    (pts : v*d≤2*m) :
    16*(chargeGoal (v*d) (depth d)*q) <
      ((n/262144+1)*depth d)*(m-(v*(d/16)+q*depth d+512*d*(n/262144))) := by
  obtain ⟨ht,hd,_⟩ := deep pd
  have a := Nat.mul_le_mul_left v (Nat.mul_div_le d 16)
  rw [Nat.mul_left_comm] at a
  have b := Nat.mul_le_mul (show q≤32*v by omega) hd
  rw [Nat.mul_left_comm q, Nat.mul_assoc] at b
  have c := Nat.mul_le_mul_right d (show 262144*(n/262144)≤32*v by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at c
  have e : 4*(m-(v*(d/16)+q*depth d+512*d*(n/262144))) ≥ v*d := by
    rw [Nat.mul_assoc 512,Nat.mul_comm d (n/262144)]
    omega
  let N := v*d
  have pn' : 0<N := Nat.mul_pos (by omega) (by omega)
  have h : 262144*(n/262144+1)>q := by omega
  have w := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos pn' ht)
  have z := Nat.mul_le_mul_right q (Nat.mul_div_le (N*depth d) 33554432)
  rw [Nat.mul_assoc,Nat.mul_comm (N*depth d) q] at z
  rw [Nat.mul_assoc 262144,Nat.mul_comm N] at w
  rw [Nat.mul_comm N (depth d)] at z
  have f := Nat.mul_le_mul_left ((n/262144+1)*depth d) e
  rw [Nat.mul_left_comm _ 4, Nat.mul_assoc (n/262144+1) _ (v*d)] at f
  change 16*(N*depth d/33554432*q)<_
  rw [Nat.mul_comm N (depth d)]
  change _ ≤ 4*_ at f
  unfold N at *
  omega
end Bridge.Clean.Network
