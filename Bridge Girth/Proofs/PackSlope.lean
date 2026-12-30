import PackLines
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

namespace Lines
variable {w C : Nat} {x y r : Point}
abbrev lex := ordered (fun a b : Nat => a < b)

theorem low (m : inc (rows C w L) r x)
    (b : Prior (move (rows C w L)) lex r x y) :
    x=y ∨ y.2 < r.2+r.1*y.1 := by
  induction b with
  | same => exact .inl rfl
  | @step q y z _ pr a ih =>
    right
    have u := (info a.1).2.2
    have v := (info a.2.1).2.2
    rcases pr with l|⟨e,l⟩
    · change q.1<r.1 at l
      have t : y.2 ≤ r.2+r.1*y.1 := by
        rcases ih with rfl|p
        · exact Nat.le_of_eq (info m).2.2
        exact Nat.le_of_lt p
      have p := Nat.mul_lt_mul_of_pos_left a.2.2 (show 0<r.1-q.1 by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at p
      have := Nat.mul_le_mul_right y.1 (Nat.le_of_lt l)
      omega
    rw [e] at v; omega

theorem separated (C w L : Nat) : Separated (move (rows C w L)) lex := by
  intro r x y e a
  rcases low e.1 a with rfl|b
  · exact Nat.lt_irrefl _ e.2.2
  rw [(info e.2.1).2.2] at b; omega

theorem lower (eh : EH n p H) (fit : C*L ≤ w) (space : L*(2*w) ≤ n) :
    C*w*L ≤ (H+1)*(p+C*w) := by
  have size : (ground n L w).length=n := by
    simp [ground,rectLen]; omega
  have a := weighted (board fit n) Thick.natStrict.lift (separated _ _ _)
    (p:=p) (H:=H) (size.symm ▸ eh)
  simpa [rows,List.length_flatMap,List.map_const',List.sum_replicate_nat,rectLen] using a

end Lines

end Bridge.Clean.Hop.Packing
