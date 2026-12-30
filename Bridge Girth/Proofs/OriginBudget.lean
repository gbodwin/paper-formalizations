import OriginPrune
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

theorem scales {Y : Type} {l : List Y} {r : List X} {f : X → Y}
    (g : Regular r f l n T) (fit : n ≤ T) :
    0 < width T n ∧ T ≤ n * width T n ∧ n * width T n ≤ 2*T ∧
    ∀ y∈l, width T n ≤ 64*mass r f y ∧ mass r f y ≤ 2*width T n := by
  have pn := Nat.lt_of_lt_of_le g.size.1 g.size.2
  have pay := room (T:=T) pn
  have high : n * width T n ≤ 2*T := by
    unfold width;rw [Nat.mul_succ]; have := Nat.mul_div_le T n;omega
  refine ⟨Nat.zero_lt_succ _,pay,high,?_⟩
  intro y m
  obtain ⟨a,b⟩ := (g.dense fit).2 y m
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pn
    rw [Nat.mul_left_comm n 64]; omega
  · apply Nat.le_of_mul_le_mul_left _ pn
    rw [Nat.mul_left_comm n 2]; omega

theorem budget {q m j a b : Nat}
    (row : q*h ≤ 8*T) (col : m*D ≤ 4*T)
    (start : 4*T+h*D*j ≤ 131072*a)
    (bill : a ≤ b+q*(h/1048576)+m*(D/1048576)+j*((D/1048576)*h)) :
    T ≤ 131072*b := by
  have load (k y : Nat) : 1048576*(k*(y/1048576)) ≤ k*y := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have l := load q h
  have r := load m D
  have c := Nat.mul_le_mul_left h (load j D)
  rw [show h*(1048576*(j*(D/1048576)))=1048576*(j*(D/1048576*h)) by ac_rfl,
    show h*(j*D)=h*D*j by ac_rfl] at c
  omega

structure Uniform {Y : Type} (r : List X) (f : X → Y) (l : List Y) (n T h : Nat) : Prop where
  nd : l.Nodup
  cover : ∀ z∈r, f z∈l
  size : l.length ≤ n ∧ n ≤ 1048576*l.length
  scale : T ≤ n*h ∧ n*h ≤ 8*T
  bound : ∀ y∈l, h ≤ 1048576*mass r f y ∧ mass r f y ≤ h
  regular : ∀ y∈l, r.length ≤ 1048576*(l.length*mass r f y) ∧
    l.length*mass r f y ≤ 1048576*r.length

theorem uniform {Y : Type} {r : List X} {l : List Y} {f : X → Y} (nd : l.Nodup)
    (cover : ∀ z∈r, f z∈l) (lim : l.length ≤ n) (pt : 0<T)
    (fit : T ≤ n*h) (hi : n*h ≤ 8*T) (large : T ≤ 131072*r.length)
    (lo : ∀ y∈l, h/1048576 < mass r f y)
    (up : ∀ z∈r, mass r f (f z) ≤ h) : Uniform r f l n T h := by
  have bound : ∀ y∈l, h ≤ 1048576*mass r f y ∧ mass r f y ≤ h := by
    intro y m
    have a := lo y m
    refine ⟨by omega,?_⟩
    have pos : 0 < (select r (fun z => f z=y)).length :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) a
    obtain ⟨z,i⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    rw [←(sel.mp i).2]; exact up z (sel.mp i).1
  have cap := capacity r f l h cover (fun y m => (bound y m).2)
  have le := Nat.le_trans (Nat.mul_le_mul_right h lim) hi
  have low := minimum r f l (h/1048576+1) nd lo
  refine ⟨nd,cover,⟨lim,?_⟩,⟨fit,hi⟩,bound,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0<h by
      by_cases hz : h=0
      · rw [hz,Nat.mul_zero] at fit;omega
      omega)
    rw [Nat.mul_assoc];omega
  intro y m
  obtain ⟨u,v⟩ := bound y m
  have left := Nat.mul_le_mul_left l.length u
  rw [Nat.mul_left_comm _ 1048576] at left
  have right := Nat.mul_le_mul_left l.length v
  omega
end Bridge.Clean.Origin
