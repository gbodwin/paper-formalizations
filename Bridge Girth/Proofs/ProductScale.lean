import ProductMargin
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

structure Bounds (s : Rows P V) (ps : List P) (vs : List V) (n T d : Nat) : Prop where
  big : 4^16≤d
  size : d≤ps.length
  many : n≤32*vs.length
  few : ps.length≤n
  fit : 2*(vs.length*d)+2*ps.length≤T
  low : ∀ x∈vs, 4*d≤mass s Prod.snd x
  high : ∀ r∈ps, mass s Prod.fst r≤512*d
  score : T ≤ 524288*(n*((n.log2+1)*depth d))

theorem bounds (D : Data E s ps vs) (a : Regular s Prod.fst ps n J)
    (b : Regular s Prod.snd vs n J) (pn : 0<n) (jt : J≤T) (tj : T≤2*J)
    (large : 2^40*n≤T) : Bounds s ps vs n T (J/(128*n)) := by
  let d := J/(128*n)
  change Bounds s ps vs n T d
  have h : 0<128*n := by omega
  have big : 4^16≤d := (Nat.le_div_iff_mul_le h).mpr (by omega)
  have w : 128*n*d≤J := Nat.mul_div_le _ _
  have z : J<128*n*(d+1) := Nat.lt_mul_div_succ _ h
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at z
  rw [Nat.mul_assoc] at w
  have large' := Nat.mul_le_mul_left n (by omega : 1≤d)
  rw [Nat.mul_one] at large'
  have c := b.dense (by omega)
  have e := a.dense (by omega)
  have low : ∀ x∈vs, 4*d≤mass s Prod.snd x := by
    intro x i
    apply Nat.le_of_mul_le_mul_left _ pn
    rw [Nat.mul_left_comm]
    have := (c.2 _ i).1
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil vs (List.length_pos_iff.mp b.size.1)
  have card := low _ hx
  rw [← dimCol D] at card
  have cap : (select ps (fun r => inc s r x)).length≤ps.length := sub.length_le
  have := a.size.2
  have dn : d≤n := by omega
  have f := Nat.mul_le_mul_right d b.size.2
  refine ⟨big,by omega,c.1,a.size.2,by omega,low,?_,?_⟩
  · intro r i
    apply Nat.le_of_mul_le_mul_left _ pn
    rw [Nat.mul_left_comm]
    have := (e.2 _ i).2
    omega
  have g : d.log2<n.log2+1 := (Nat.log2_lt (by omega)).mpr (Nat.lt_of_le_of_lt dn Nat.lt_log2_self)
  have z' := Nat.mul_le_mul_left n (Nat.le_trans (deep big).2.2
    (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_right (depth d) (show d.log2+1≤n.log2+1 by omega))))
  rw [Nat.mul_left_comm n 1024] at z'
  change T≤524288*(n*((n.log2+1)*depth d))
  omega
end Bridge.Clean.Network
