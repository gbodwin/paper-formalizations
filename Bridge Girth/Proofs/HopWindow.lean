import AllHop
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

theorem twinSafe (n : Nat) : Separated (opposed n) (· < ·) := by
  intro r x y e g
  have up : ∀ z, Prior (opposed n) (· < ·) r x z → x=z ∨ (r=1 ∧ x<z) := by
    intro z a
    induction a with
    | same => exact .inl rfl
    | step _ pr b ih =>
      change _ < r at pr
      unfold opposed at b e; omega
  have := up y g
  unfold opposed at e; omega

theorem base (eh : EH n p H) : 2*n ≤ (H+1)*(p+2) := by
  have h := weighted (twinData (n := n) (p := 2) (by decide)) Thick.natStrict
    (twinSafe n) (p := p) (H := H) (by simpa)
  simpa only [twinSize,List.length_range] using h

theorem nonzero (eh : EH n p H) (hn : 2 ≤ n) : 0 < H := by
  let G := fun x y c : Nat => x=0 ∧ y=1 ∧ c=1
  have ok : Valid G (List.range n) := by
    unfold Valid G; simp only [List.mem_range]; intros; constructor <;> intros <;> omega
  obtain ⟨S,_,h⟩ := eh _ _ _ List.nodup_range List.length_range ok
  have t : Trip G 0 1 1 1 := .go (c := 1) ⟨rfl,rfl,rfl⟩ (.stay _)
  obtain ⟨_,m,_,le,g⟩ := h t
  by_cases a : m=0
  · subst m; cases g
  omega

theorem exactRange (sys : Feasible true n p p T) (eh : EH n p H)
    (hn : 2 ≤ n) (hp : 2 ≤ p)
    {h m u : Nat} (pos : 0<m) (gap : h<(m*m*u)^m)
    (ph : 0<h) (pb : 0<m*u) (room : n ≤ (m*u)^h) (fit : u*(p*p) ≤ n) :
    T ≤ 16*m*H*p := by
  have c := Time.Nest.Scale.Iter.iterated (feasibleForever sys (2*m+3))
    (Nat.le_refl _) pos gap ph pb room
  have a := Nat.mul_le_mul_left (5*m) fit
  have cn : T ≤ 8*m*n := by rw [show 8=3+5 by rfl,Nat.add_mul,Nat.add_mul]; omega
  have b := Nat.le_trans (base eh) (Nat.mul_le_mul
    (show H+1 ≤ 2*H by have := nonzero eh hn; omega) (show p+2 ≤ 2*p by omega))
  have z : n ≤ 2*H*p := by
    rw [show 2*H*(2*p)=2*(2*H*p) by ac_rfl] at b; omega
  exact Nat.le_trans cn (Nat.le_trans (Nat.mul_le_mul_left _ z)
    (Nat.le_of_eq (by rw [show 16=8*2 by rfl]; ac_rfl)))

theorem unrestricted (sys : Feasible true n p p T) (eh : EH n p H)
    (hn : 2 ≤ n) (space : min n p ≤ 2^j) :
    T ≤ 1056*(j+1)*H*H*p := by
  have a : H+1 ≤ 2*H := by have := nonzero eh hn; omega
  apply Nat.le_trans (general sys eh space)
  apply Nat.le_trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ (Nat.mul_le_mul a a)))
  apply Nat.le_of_eq; rw [show 1056=264*2*2 by rfl]; ac_rfl

end Bridge.Clean.Hop
