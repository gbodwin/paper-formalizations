import LPOriginal
set_option autoImplicit false
namespace Bridge.Clean.Quadratic
open Sampling
open scoped Classical
variable {q : Nat} [NeZero q]

def Prime (q : Nat) := 2≤q ∧ ∀ a, 0<a → a<q → Nat.Coprime q a
abbrev Poly (q : Nat) := Fin q × Fin q × Fin q
def eval (f : Poly q) (x : Fin q) := f.1*x*x + f.2.1*x + f.2.2
def slope (f : Poly q) (x : Fin q) := (f.1+f.1)*x + f.2.1

variable {f g : Poly q} {x y : Fin q}
theorem cancel (p : Prime q) {a b : Fin q} (h : a*b=0) (n : a≠0) : b=0 := by
  have d : q ∣ a.val*b.val := Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val h)
  have z : 0<a.val := Nat.pos_of_ne_zero (fun e => n (Fin.ext e))
  have r := (p.2 _ z a.isLt).dvd_of_dvd_mul_left d
  exact Fin.ext ((Nat.mod_eq_of_lt b.isLt).symm.trans (Nat.dvd_iff_mod_eq_zero.mp r))

theorem secant (f : Poly q) (x y : Fin q) :
    eval f x - eval f y = (x-y)*(f.1*(x+y)+f.2.1) := by
  unfold eval
  grind

theorem equal (p : Prime q) (n : x≠y) (i : eval f x=eval g x) (j : eval f y=eval g y) :
    f.1*(x+y)+f.2.1=g.1*(x+y)+g.2.1 := by
  have h := secant f x y
  have e := secant g x y
  have w := cancel p (a:=x-y) (b:=(f.1*(x+y)+f.2.1)-(g.1*(x+y)+g.2.1))
    (by grind) (by grind)
  grind

theorem reverse (p : Prime q) (n : x≠y) (i : eval f x=eval g x) (j : eval f y=eval g y) :
    slope f x + slope f y = slope g x + slope g y := by
  have := equal p n i j
  unfold slope
  grind

theorem tie (i : eval f x=eval g x) (h : slope f x=slope g x) (e : f.1=g.1) : f=g := by
  unfold slope at h
  unfold eval at i
  exact Prod.ext e (Prod.ext (by grind) (by grind))

theorem lemma12 (p : Prime q) (n : x≠y) (i : eval f x=eval g x) (j : eval f y=eval g y)
    (h : slope f x=slope g x) : f=g := by
  have := equal p n i j
  unfold slope at h
  have z := cancel p (a:=x-y) (b:=f.1-g.1) (by grind) (by grind)
  exact tie i (by unfold slope;exact h) (by grind)
end Bridge.Clean.Quadratic
