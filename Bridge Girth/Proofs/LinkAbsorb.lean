import LinkWindow
set_option autoImplicit false
namespace Bridge.Clean.Distance.Link
open scoped Classical
open Hop
variable {P V R : Type} {s : Scale R} {G : Graph V} {vs : List V} {x y z : V}
  {b : R} {i j m k n p h c d T : Nat} {U : List (V × V)} {J : Arcs}
variable {N : Naming vs}
variable {E : Edge P V} {A : P → P → Prop} {B : Rows P V} {ps : List P} {r : P}

open Hop.Packing
variable {C L w : Nat}

theorem size (cap : C^3*n≤p*p) (hp : 0<p) (a : 3*(L*p) ≤ 2*(C*n)) :
    C*L*(L*2) ≤ n := by
  have b := Nat.mul_le_mul a a
  have t : 9*(C*L*(L*2)*(p*p)) ≤ 8*(n*(p*p)) := by
    calc
      _ = 2*C*(3*(L*p)*(3*(L*p))) := by rw [show 9=3*3 by rfl];ac_rfl
      _ ≤ 2*C*(2*(C*n)*(2*(C*n))) := Nat.mul_le_mul_left _ b
      _ = 8*(n*(C^3*n)) := by rw [show 8=2*2*2 by rfl,Nat.pow_succ,Nat.pow_two];ac_rfl
      _ ≤ 8*(n*(p*p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)
  exact Nat.le_of_mul_le_mul_right (show C*L*(L*2)*(p*p)≤n*(p*p) by omega) (Nat.mul_pos hp hp)

theorem absorb (u : DenseScale s) (dp : DP s (attained s) n p k)
    (fit : p≤n*n) (hn : 2≤n) (pc : 0<C) (cap : C^3*n≤p*p) :
    C*n ≤ 16*k := by
  have b := pairHalf u dp fit hn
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
  have sl : C*L≤w := (Nat.le_div_iff_mul_le (by omega : 0<L*2)).mpr (size cap hp upper)
  have sp : L*(2*w)≤n := by rw [← Nat.mul_assoc];exact Nat.mul_div_le _ _
  have cp : C*w≤p := by
    have l : C*n < (2*p)*L := Nat.lt_mul_div_succ _ (by omega)
    have h := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C sp) l
    rw [show C*(L*(2*w))=2*L*(C*w) by ac_rfl,show 2*p*L=2*L*p by ac_rfl] at h
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h)
  have z := slopes u dp fit hn sl sp cp
  have pw := Nat.lt_of_lt_of_le (Nat.mul_pos pc pl) sl
  have q : n < L*2*(w+1) := Nat.lt_mul_div_succ _ (by omega)
  have t := Nat.le_trans (Nat.le_of_lt q) (Nat.mul_le_mul_left _ (show w+1≤2*w by omega))
  have j := Nat.mul_le_mul_left C t
  rw [show C*(L*2*(2*w))=4*(C*w*L) by rw [show 4=2*2 by rfl];ac_rfl] at j
  omega

end Bridge.Clean.Distance.Link
