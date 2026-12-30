import BigBand
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


variable {B j : Nat}

theorem replacement (sys : Feasible true n p p T) (hn : 0<n)
    (pb : 0<B) (space : n < B^j) :
    ∃ U, Yield n (p+16*B*n) U ∧ T ≤ 4*j*U := by
  obtain ⟨_,_,_,_,_,_,_,o,D,g,rfl,rfl,rfl⟩ := sys
  exact largeBand D o (uncap D g) hn pb space

theorem parameter (sys : Feasible true n p p T) (eh : EH n p H)
    (hn : 0<n) (pb : 0<B) (space : n < B^j) :
    T ≤ 4*j*((H+1)*(2*p+16*B*n)) := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,D,o,g,rfl,b,h⟩,c⟩ := replacement sys hn pb space
  apply Nat.le_trans c
  apply Nat.mul_le_mul_left
  exact Nat.le_trans h (Nat.le_trans (weighted D o g eh)
    (Nat.mul_le_mul_left _ (by omega)))

theorem linear (sys : Feasible true n p p T) (eh : EH n p H)
    (hn : 2≤n) (pb : 0<B) (space : n < B^j) (budget : B*n ≤ p) :
    T ≤ 144*j*H*p := by
  have h := nonzero eh hn
  have a : 2*p+16*B*n ≤ 18*p := by rw [Nat.mul_assoc 16]; omega
  apply Nat.le_trans (parameter sys eh (by omega) pb space)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show H+1≤2*H by omega) a))
  exact Nat.le_of_eq (by rw [show 144=4*2*18 by decide]; ac_rfl)

theorem logarithmic (sys : Feasible true n p p T) (eh : EH n p H)
    (hn : 2≤n) (space : n<2^j) : T ≤ 256*j*H*(p+n) := by
  have h := nonzero eh hn
  have a : 2*p+16*2*n ≤ 32*(p+n) := by omega
  apply Nat.le_trans (parameter sys eh (by omega) (by decide) space)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show H+1≤2*H by omega) a))
  exact Nat.le_of_eq (by rw [show 256=4*2*32 by decide]; ac_rfl)

end Bridge.Clean.Hop.Core
