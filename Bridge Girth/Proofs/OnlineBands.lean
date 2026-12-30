import OnlineScale
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}
open Dye
variable {rs : List P}
variable {M U W : Arcs} {a₀ b₀ : Nat}
variable {N : Link.Naming vs} {c : Scale R} {C L h width : Nat}
open Hop.Packing
theorem absorb (u : Estimate n p k) (hn : 2≤n) (pc : 0<C) (cap : C^3*n≤p*p) :
    C*n ≤ 16*k := by
  have b := u.half
  have hp : 0<p := by
    have := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos pc) (show 0<n by omega)) cap
    exact Nat.pos_of_mul_pos_left this
  by_cases small : C*n≤8*p
  · omega
  let L := C*n/(2*p)+1
  let w := n/(L*2)
  have pl : 0<L := Nat.succ_pos _
  have upper : 3*(L*p) ≤ 2*(C*n) := by
    have m := Nat.div_mul_le_self (C*n) (2*p)
    rw [← Nat.mul_assoc,Nat.mul_right_comm,Nat.mul_two] at m
    unfold L
    rw [Nat.add_mul,Nat.one_mul];omega
  have sl : C*L≤w := (Nat.le_div_iff_mul_le (by omega : 0<L*2)).mpr (Link.size cap hp upper)
  have sp : L*(2*w)≤n := by rw [← Nat.mul_assoc];exact Nat.mul_div_le _ _
  have cp : C*w≤p := by
    have l : C*n < (2*p)*L := Nat.lt_mul_div_succ _ (by omega)
    have h := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C sp) l
    rw [show C*(L*(2*w))=2*L*(C*w) by ac_rfl,show 2*p*L=2*L*p by ac_rfl] at h
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h)
  have z := slopes u sl sp cp
  have pw := Nat.lt_of_lt_of_le (Nat.mul_pos pc pl) sl
  have q : n < L*2*(w+1) := Nat.lt_mul_div_succ _ (by omega)
  have t := Nat.le_trans (Nat.le_of_lt q) (Nat.mul_le_mul_left _ (show w+1≤2*w by omega))
  have j := Nat.mul_le_mul_left C t
  rw [show C*(L*2*(2*w))=4*(C*w*L) by rw [show 4=2*2 by rfl];ac_rfl] at j
  omega

theorem dense (u : Estimate n p k) (hn : 2≤n) (sys : Feasible true n p p T)
    (ph : 0<h) (cap : n*p≤2^h) (budget : (allowance h)^3*n≤p*p) :
    T ≤ 38*k := by
  have a := additive u sys ph (Nat.le_trans sys.area (by rwa [Nat.mul_comm]))
  have b := absorb u hn (C:=allowance h) (by unfold allowance rounds;omega) budget
  have c := u.half
  rw [Nat.mul_assoc 2] at a
  omega

theorem diagonal (u : Estimate n p k) (hn : 2≤n) (sys : Feasible true n p p T)
    (budget : n≤p) : T ≤ (6+4*allowance 256)*k := by
  by_cases b : p.log2<128
  · have lt : p < 2^128 :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) b)
    have h : n*p ≤ 2^256 := by
      rw [show 256=128+128 by rfl,Nat.pow_add]
      exact Nat.mul_le_mul (by omega) (by omega)
    have a := additive u sys (by decide : 0<256) (Nat.le_trans sys.area
      (by rwa [Nat.mul_comm]))
    have c := u.half
    have t := Nat.mul_le_mul_left (2*allowance 256) (show n≤2*k by omega)
    rw [Nat.add_mul,show 4*allowance 256*k=2*allowance 256*(2*k)
      by rw [show 4=2*2 by rfl];ac_rfl]
    omega
  let j := p.log2
  have pow : allowance (2*(j+1)) ^ 3 ≤ p :=
    Nat.le_trans (Nat.pow_le_pow_left (poly j) 3) (Nat.le_trans (grows (Nat.le_of_not_gt b))
      (Nat.log2_self_le (by omega)))
  have space : n*p ≤ 2^(2*(j+1)) := by
    rw [Nat.two_mul,Nat.pow_add]
    have z : p ≤ 2^(j+1) := Nat.le_of_lt Nat.lt_log2_self
    exact Nat.mul_le_mul (Nat.le_trans budget z) z
  exact Nat.le_trans (dense u hn sys (by omega) space (Nat.mul_le_mul pow budget))
    (Nat.mul_le_mul_right k (by decide))


end Bridge.Clean.Distance.Online
