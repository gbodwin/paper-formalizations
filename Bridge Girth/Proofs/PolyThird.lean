import PolyDerivative
set_option autoImplicit false
namespace Bridge.Clean.Quadratic
open Sampling
open scoped Classical
variable {q : Nat} [NeZero q]

variable {f g : Poly q} {x y : Fin q}
def rank (x : Fin q) (f : Poly q) := (slope f x).val*q + f.1.val
def third (x : Fin q) (f : Poly q) := 3*rank x f/(q*q)

omit [NeZero q] in
theorem rankLt (x : Fin q) (f : Poly q) : rank x f < q*q := by
  have l := Nat.mul_le_mul_right q (slope f x).isLt
  rw [Nat.succ_mul] at l
  unfold rank
  omega

theorem partLt (x : Fin q) (f : Poly q) : third x f < 3 :=
  (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q)))).mpr
    (Nat.mul_lt_mul_of_pos_left (rankLt _ _) (by decide))

theorem width (e : third x f=third x g) : 3*rank x g < 3*rank x f+q*q := by
  have b := Nat.lt_mul_div_succ (3*rank x g) (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q)))
  rw [Nat.mul_add,Nat.mul_one] at b
  have a := Nat.mul_div_le (3*rank x f) (q*q)
  unfold third at e
  rw [e] at a
  omega

omit [NeZero q] in
theorem odd (p : Prime q) (ne : q≠2) : q=2*(q/2)+1 := by
  have h := p.1
  by_cases z : q=2*(q/2)
  · have t := (p.2 2 (by decide) (by omega)).dvd_of_dvd_mul_left
      (show q ∣ 2*(q/2) from ⟨1,by omega⟩)
    have := Nat.le_of_dvd (by omega) t
    omega
  omega

omit [NeZero q] in
theorem sizeTwo (z : q=2) (e : third x f=third x g) :
    slope f x=slope g x := by
  subst q
  apply Fin.ext
  unfold third rank at e
  simp only [show 2*2=4 by decide] at e
  have h : ∀ a b : Fin 2, 3*(a.val*2+b.val)/4=0 ↔ a.val=0 := by
    intro a b
    rw [Nat.div_eq_zero_iff]
    omega
  exact (show (slope f x).val=(slope g x).val by
    have s := h (slope f x) f.1
    have t := h (slope g x) g.1
    omega)

theorem gap (p : Prime q) (i : third x f=third x g)
    (h : rank x f < rank x g) (n : slope f x≠slope g x) :
    (slope f x).val < (slope g x).val ∧ 2*(slope g x).val < q+2*(slope f x).val := by
  have ne : q≠2 := fun e => n (sizeTwo e i)
  have o := odd p ne
  have a := width i
  unfold rank at h a
  constructor
  · apply Classical.byContradiction
    intro bad
    have m := Nat.mul_le_mul_right q (show (slope g x).val+1≤(slope f x).val
      by have b := fun e => n (Fin.ext e);omega)
    rw [Nat.succ_mul] at m
    omega
  apply Classical.byContradiction
  intro bad
  have m := Nat.mul_le_mul_right q (show q+1+2*(slope f x).val≤2*(slope g x).val by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2,Nat.mul_assoc 2] at m
  have j := Nat.mul_le_mul_right q (show 3≤q by have := p.1;omega)
  omega
end Bridge.Clean.Quadratic
