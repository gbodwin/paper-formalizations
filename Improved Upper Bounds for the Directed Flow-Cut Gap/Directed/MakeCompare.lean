import Directed.MakeLog
namespace Directed.Maker

/-- A strict logarithmic comparison with no floating-point approximation. -/
def logarithmic (n : ℕ) (a b : ℚ) :=
  decide (n^(b.num.natAbs*a.den) < 2^(a.num.natAbs*b.den))

theorem fraction (a : ℚ) (ha : 0 ≤ a) :
    (a:ℝ) * a.den = a.num.natAbs := by
  have h : (a.num.natAbs : ℚ)/(a.den:ℚ) = a := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ha),Rat.num_div_den]
  have e := (div_eq_iff (by exact_mod_cast a.den_pos.ne' : (a.den:ℚ) ≠ 0)).mp h
  exact_mod_cast e.symm

theorem logarithmic_spec {n : ℕ} (hn : 0 < n) : Test (logarithmic n) (logTwo n) := by
  intro a b ha hb
  rw [logarithmic,decide_eq_true_eq,← log_spec hn,Nat.cast_mul,Nat.cast_mul,
    ← fraction a ha,← fraction b hb]
  have p : (0:ℝ) < a.den*b.den :=
    mul_pos (Nat.cast_pos.mpr a.den_pos) (Nat.cast_pos.mpr b.den_pos)
  conv_rhs => rw [← mul_lt_mul_iff_left₀ p]
  constructor <;> intro h <;> linarith only [h]
end Directed.Maker
