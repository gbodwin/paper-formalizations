import Order58
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : Local F J V} {i j : ℕ} {x y : Site F J} {u v : V}

theorem putEq (g : 0 < i) (a : i<2*l)
    (m : put F J t i x u=put F J t j y v) : i=j ∧ x=y ∧ u=v := by
  unfold put at m
  rw [dite_eq_left (And.intro g a)] at m
  split at m
  · rename_i f
    obtain ⟨e,p⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj m))
    have k := congrArg Fin.val e
    dsimp at k
    exact ⟨by omega,Prod.mk.inj p⟩
  contradiction

theorem offWire (g : 0 < i) (a : i<2*l) {e : Bridge F J} (p : j<t)
    (m : put F J t i x u=wire F J P t e j)
    (n : put F J t i x v=wire F J P t e (j+1)) : False := by
  have s : j=0 := by
    by_contra h
    rw [wire,dite_eq_right h,dite_eq_left p] at m
    exact apart F J _ _ _ _ _ m
  have b : ¬j+1<t := by
    intro h
    rw [wire,dite_eq_right (by omega),dite_eq_left h] at n
    exact apart F J _ _ _ _ _ n
  rw [wire,dite_eq_left s] at m
  rw [wire,dite_eq_right (by omega),dite_eq_right b] at n
  rcases e with ⟨r,z,c|c⟩ <;> simp only [beginAt,endAt] at m n <;>
    have := (putEq F J g a m).1 <;> have := (putEq F J g a n).1 <;> omega

theorem piecePut (g : 0 < i) (a : i<2*l)
    (w : Piece F J P t E (put F J t i x u) (put F J t i x v)) : E i x u v := by
  generalize e : put F J t i x u=r at w
  generalize f : put F J t i x v=s at w
  cases w with
  | inner _ _ p =>
    obtain ⟨rfl,rfl,rfl⟩ := putEq F J g a e
    rw [(putEq F J g a f).2.2];exact p
  | part p => exact False.elim (offWire F J P g a p e f)

end Tower
end
