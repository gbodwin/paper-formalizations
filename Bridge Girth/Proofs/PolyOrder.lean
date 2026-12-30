import PolyThird
set_option autoImplicit false
namespace Bridge.Clean.Quadratic
open Sampling
open scoped Classical
variable {q : Nat} [NeZero q]

variable {f g : Poly q} {x y : Fin q}

theorem opposed (p : Prime q) (n : x≠y) (i : eval f x=eval g x) (j : eval f y=eval g y)
    (a : third x f=third x g) (b : third y f=third y g)
    (e : rank x f<rank x g) (w : rank y f<rank y g) : False := by
  have neq : f≠g := fun z => by subst g;omega
  obtain ⟨r,t⟩ := gap p a e (fun h => neq (lemma12 p n i j h))
  obtain ⟨s,u⟩ := gap p b w (fun h => neq (lemma12 p n.symm j i h))
  let c := (slope f x).val+(slope f y).val
  let d := (slope g x).val+(slope g y).val
  have eq : c%q=d%q := congrArg Fin.val (reverse p n i j)
  have ok : c<d ∧ d<c+q := by unfold c d;omega
  have j := Nat.mod_add_div c q
  have k := Nat.mod_add_div d q
  have le := Nat.div_le_div_right (c:=q) (Nat.le_of_lt ok.1)
  have l := Nat.mul_le_mul_left q (show c/q+1≤d/q by
    by_cases e : c/q=d/q
    · rw [e] at j;omega
    omega)
  rw [Nat.mul_add,Nat.mul_one] at l
  omega

abbrev Label (q : Nat) := Fin q × Fin q × Nat
def place (x : Fin q) (f : Poly q) : Label q := (x,eval f x,third x f)
def precedes (q : Nat) : Edge (Label q) (Poly q) :=
  fun r f g => place r.1 f=r ∧ place r.1 g=r ∧ rank r.1 f<rank r.1 g

theorem lemma13 (p : Prime q) {r s : Label q} (a : precedes q r f g) (b : precedes q s f g) :
    r=s := by
  by_cases z : r.1=s.1
  · exact a.1.symm.trans ((congrArg (fun i => place i f) z).trans b.1)
  have h := Prod.mk.inj (a.1.trans a.2.1.symm)
  have k := Prod.mk.inj (b.1.trans b.2.1.symm)
  have x := Prod.mk.inj h.2
  have y := Prod.mk.inj k.2
  exact False.elim (opposed p z x.1 y.1 x.2 y.2 a.2.2 b.2.2)
end Bridge.Clean.Quadratic
