import Weak.Mass
namespace Directed.LDD
open Maker Height

/-- The old explicit right-hand power on an actual initial mass.
The lower bound holds independently of the proposed second mass. -/
theorem huge (k : ℕ) (b : ℚ) :
    Small (k+12) (len k) ∧ 1 < len k ∧ len k ≤ 2 ∧
    2^k ≤ ((2:ℕ)^((mass k).num.natAbs*b.den)).log2 := by
  obtain ⟨l,u,t,m⟩ := parameters k
  refine ⟨t,l,u,?_⟩
  have d : (mass k).den = 2^k := by
    rw [m,Rat.natCast_add_den,Rat.den_inv,Rat.num_natCast,ite_eq_right (by positivity),Int.natAbs_natCast]
  have a : 1 ≤ mass k := by
    rw [m]
    exact le_add_of_le_of_nonneg (by exact_mod_cast (show 1 ≤ 2*q by have := count.1; omega))
      (by positivity)
  have y := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℚ) (mass k).den)
  rw [one_mul,Rat.mul_den_eq_num,d] at y
  have n : (↑(2^k:ℕ):ℤ) ≤ (mass k).num := by exact_mod_cast y
  rw [Nat.log2_two_pow]
  exact le_trans (show 2^k ≤ (mass k).num.natAbs by omega)
    (Nat.le_mul_of_pos_right _ b.den_pos)

/-- A direct exact comparison when n is a power of two. -/
def short (p : ℕ) (a b : ℚ) :=
  decide (p * (b.num.natAbs * a.den) < a.num.natAbs * b.den)

theorem equivalent (p : ℕ) : short p = logarithmic (2^p) := by
  funext a b
  simp only [short,logarithmic,← pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]

theorem digits {p u v j : ℕ} {a b : ℚ} (ha : Small u a) (hb : Small v b) (hp : p ≤ 2^j) :
    p * (b.num.natAbs * a.den) ≤ 2^(j+v+u) ∧ a.num.natAbs * b.den ≤ 2^(u+v) := by
  rw [pow_add,pow_add,pow_add,← mul_assoc]
  exact ⟨Nat.mul_le_mul (Nat.mul_le_mul hp hb.1) ha.2,Nat.mul_le_mul ha.1 hb.2⟩

def compare (n : ℕ) :=
  if n = 2^n.log2 then short n.log2 else logarithmic n

theorem compare_eq (n : ℕ) : compare n = logarithmic n := by
  unfold compare
  split
  next e => rw [equivalent,← e]
  rfl
end Directed.LDD
