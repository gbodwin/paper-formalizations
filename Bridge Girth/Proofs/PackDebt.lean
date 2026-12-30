import PackCut
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

variable {u v : Rows P V} {j : Nat}

structure Split (E : Edge P V) (s u v : Rows P V) (S : V → Prop) (h : Nat) : Prop where
  left : u.Sublist s
  right : v.Sublist s
  cover : ∀ z ∈ u, S z.2
  off : ∀ z ∈ v, ¬ S z.2
  across : Across E u v ∨ Across E v u
  small : 2*u.length ≤ s.length
  less : v.length < s.length
  cost : 2*h*(s.length-(u.length+v.length)) ≤ u.length
  sum : u.length+v.length ≤ s.length

def Tough (E : Edge P V) (s : Rows P V) (d h : Nat) :=
  (∀ z ∈ s, d ≤ mass s Prod.snd z.2) ∧ ¬Ranked E s ∧
    ¬∃ u v S, Split E s u v S h

def Bill (h j T U d n : Nat) :=
  2*h*T ≤ 2*h*(U+d*n)+j*T

theorem lowBill {T' U n' : Nat} (low : T ≤ T'+d) (sm : T' ≤ T)
    (nv : n'+1≤n) (b : Bill h j T' U d n') : Bill h j T U d n := by
  unfold Bill at *
  have a := Nat.mul_le_mul_left (2*h) low
  have l := Nat.mul_le_mul_left (2*h) (Nat.add_le_add_left (Nat.mul_le_mul_left d nv) U)
  rw [Nat.mul_succ,← Nat.add_assoc,Nat.mul_add (2*h) _ d] at l
  rw [Nat.mul_add] at a
  have := Nat.mul_le_mul_left j sm
  omega

theorem splitBill {a b U W n' n'' Y : Nat} (cost : 2*h*(T-(a+b)) ≤ a)
    (sum : a+b ≤ T) (nv : n'+n''=n) (sy : U+W≤Y)
    (l : Bill h j a U d n') (r : Bill h (j+1) b W d n'') :
    Bill h (j+1) T Y d n := by
  unfold Bill at *
  have m := Nat.mul_le_mul_left (j+1) sum
  rw [Nat.mul_add,Nat.add_mul _ 1 a,Nat.one_mul] at m
  have g := Nat.mul_le_mul_left (2*h) (Nat.add_le_add_right sy (d*n))
  rw [← nv,Nat.mul_add d n' n'',Nat.add_add_add_comm, Nat.mul_add (2*h)] at g
  rw [← nv,Nat.mul_add d n' n'']
  rw [Nat.mul_sub,Nat.mul_add] at cost
  omega

end Bridge.Clean.Hop.Packing
