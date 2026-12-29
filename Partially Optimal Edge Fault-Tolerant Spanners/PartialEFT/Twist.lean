import PartialEFT.Order
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp

namespace PartialEFT.Suzuki
open Incidence
noncomputable section

abbrev Binary (i : ℕ) := GaloisField 2 (2*i+1)

theorem binary_card (i : ℕ) : Nat.card (Binary i) = fieldSize i := by
  rw [field_eq]
  exact GaloisField.card _ _ (by omega)

/-- A Tits automorphism in characteristic two. -/
structure Twist (K : Type) [Field K] where
  aut : K ≃+* K
  twice : ∀ x, aut (aut x) = x^2

variable {K : Type} [Field K] [CharP K 2]

theorem full_power (i : ℕ) (x : Binary i) : x^(2^(2*i+1)) = x := by
  let _ := Fintype.ofFinite (Binary i)
  have b := binary_card i
  rw [Nat.card_eq_fintype_card,field_eq] at b
  rw [← b]
  exact FiniteField.pow_card x

def frob (i j : ℕ) : Binary i ≃+* Binary i :=
  RingEquiv.ofBijective (iterateFrobenius (Binary i) 2 j)
    (Finite.injective_iff_bijective.mp (iterateFrobenius (Binary i) 2 j).injective)

theorem frob_apply (i j : ℕ) (x : Binary i) : frob i j x = x^(2^j) := rfl

def twist (i : ℕ) : Twist (Binary i) where
  aut := frob i (i+1)
  twice x := by
    rw [frob_apply,frob_apply,← pow_mul,← pow_add,show i+1+(i+1) = 2*i+1+1 by omega,
      pow_succ _ (2*i+1),pow_mul,full_power]

theorem twist_apply (i : ℕ) (x : Binary i) : (twist i).aut x = x^(2^(i+1)) := rfl

theorem twist_inv (i : ℕ) (x : Binary i) : (twist i).aut.symm x = x^(2^i) := by
  apply (twist i).aut.injective
  rw [RingEquiv.apply_symm_apply,twist_apply,← pow_mul,← pow_add,show i+(i+1) = 2*i+1 by omega,
    full_power]

namespace Twist
variable (T : Twist K)

omit [CharP K 2] in
theorem fixed (x : K) : T.aut x = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have eq := T.twice x
    rw [h,h] at eq
    have z : x*(x-1)=0 := by rw [mul_sub,mul_one,← sq,← eq,sub_self]
    exact (mul_eq_zero.mp z).imp_right sub_eq_zero.mp
  · rintro (rfl|rfl) <;> simp

theorem no_shift (x : K) : T.aut x ≠ x+1 := by
  intro h
  have eq := T.twice x
  rw [h,map_add,map_one,h,add_assoc,CharTwo.add_self_eq_zero,add_zero] at eq
  have z : x*(x-1)=0 := by rw [mul_sub,mul_one,← sq,← eq,sub_self]
  rcases (mul_eq_zero.mp z).imp_right sub_eq_zero.mp with e|e <;> simp [e] at h

/-- Fourth coordinate of the normalized Suzuki–Tits ovoid. -/
def norm (x y : K) := T.aut x*x^2+x*y+T.aut y

omit [CharP K 2] in
theorem norm_shift (x z : K) :
    T.norm x (T.aut x*x*z) = T.aut x*x^2*(1+z+T.aut z) := by
  unfold norm
  rw [map_mul,map_mul,T.twice]
  ring

theorem norm_zero (x y : K) : T.norm x y = 0 ↔ x=0 ∧ y=0 := by
  by_cases h : x = 0
  · simp [norm,h]
  have k : T.aut x ≠ 0 := by simpa using h
  let z := y / (T.aut x*x)
  have a : T.aut x*x*z = y := mul_div_cancel₀ _ (mul_ne_zero k h)
  have b : 1+z+T.aut z ≠ 0 := by
    intro t
    exact T.no_shift z (by grind)
  have d := T.norm_shift x z
  rw [a] at d
  exact iff_of_false (d.symm ▸ mul_ne_zero (mul_ne_zero k (pow_ne_zero 2 h)) b)
    (fun m => h m.1)
end Twist
end
end PartialEFT.Suzuki
