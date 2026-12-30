import BranchCost
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

variable {p T I u0 : Nat}

theorem finite (sys : Feasible true n p k T)
    (lim : 2*m+3 ≤ k) (pos : 0<m) (gap : h<B^m)
    (ph : 0<h) (pb : 0<b) (room : n ≤ b^h) (d : Nat) :
    d*T ≤ d*(d+2*m)*n+(B+4*d*b)*(p*p) := by
  obtain ⟨_,_,_,_,_,_,_,mode,D,f,rfl,rfl,rfl⟩ := sys
  obtain ⟨F⟩ := divide (A := _) D ph pb room
  exact main (show Params (law D mode f (by omega)) D F B m from ⟨lim,pos,gap⟩) d

theorem iterated (sys : Feasible true n p k T)
    (lim : 2*m+3 ≤ k) (pos : 0<m) (gap : h<(m*m*u0)^m)
    (ph : 0<h) (pb : 0<m*u0) (room : n ≤ (m*u0)^h) :
    T ≤ 3*m*n+5*m*(u0*(p*p)) := by
  have a := finite sys lim pos gap ph pb room m
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans a
  apply Nat.le_of_eq
  rw [Nat.mul_add m (3*m*n),show m+2*m=3*m by omega,
    show m*m*u0 + 4*m*(m*u0)=5*(m*m*u0) by
      rw [show 5=1+4 by rfl,Nat.add_mul,Nat.one_mul]; ac_rfl]
  ac_rfl

theorem comparison (sys : Maximum true n p k T) (best : InfiniteMax true n p I)
    (hp : 2 ≤ p) (lim : 2*m+3 ≤ k) (pos : 0<m) (gap : h<(m*m*u0)^m)
    (ph : 0<h) (pb : 0<m*u0) (room : n ≤ (m*u0)^h) (fit : u0*(p*p) ≤ n) :
    2*n ≤ I ∧ I ≤ T ∧ T ≤ 8*m*n ∧ T ≤ 4*m*I := by
  have cap := iterated sys.1 lim pos gap ph pb room
  have w := Nat.mul_le_mul_left (5*m) fit
  have z : T ≤ 8*m*n := by rw [show 8=3+5 by rfl,Nat.add_mul,Nat.add_mul]; omega
  have lo := best.2 _ (twinFeasible true n p p hp)
  refine ⟨lo,sys.2 _ (feasibleForever best.1 k),z,?_⟩
  exact Nat.le_trans z (Nat.le_trans (Nat.le_of_eq (by rw [show 8=4*2 by rfl]; ac_rfl))
    (Nat.mul_le_mul_left (4*m) lo))

theorem boundary (sys : Maximum true n p k T) (best : InfiniteMax true n p I)
    (hp : 2 ≤ p) (lim : 2*m+3 ≤ k) (pos : 0<m) (gap : h<(m*m)^m)
    (ph : 0<h) (room : n ≤ m^h) (fit : p*p ≤ n) :
    2*n ≤ I ∧ I ≤ T ∧ T ≤ 8*m*n ∧ T ≤ 4*m*I := by
  exact comparison (u0 := 1) sys best hp lim pos (by simpa using gap) ph
    (by simpa) (by simpa) (by simpa)

theorem three (sys : Maximum true n p k T) (best : InfiniteMax true n p I)
    (hp : 2 ≤ p) (hk : 9 ≤ k) (room : n ≤ 3^728) (fit : p*p ≤ n) :
    2*n ≤ I ∧ I ≤ T ∧ T ≤ 24*n ∧ T ≤ 12*I :=
  boundary (m := 3) sys best hp hk (by decide) (by decide : 728<(3*3)^3)
    (by decide) room fit

end Bridge.Clean.Time.Nest.Scale.Iter
