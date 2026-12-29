import EpicFail.BaselineUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EpicFail.Bounds
variable {c j n f k i m h : ℕ} {a b : ℝ}

theorem real_term (pos : 0 < k) (ha : a*k = (i : ℝ)) (hb : b*k = (m : ℝ))
    (cap : j^k ≤ c^k * (n^i*f^m)) :
    (j : ℝ) ≤ c * ((n : ℝ)^a * (f : ℝ)^b) := by
  apply le_of_pow_le_pow_left₀ pos.ne' (by positivity)
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg f),ha,hb,Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast cap

theorem real_base (pos : 0 < k) (cap : j^k ≤ c^k*n^(k+1)) :
    (j : ℝ) ≤ c * (n : ℝ)^(1+1/(k : ℝ)) := by
  have h : (1+1/(k : ℝ))*k = (↑(k+1 : ℕ) : ℝ) := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ (by positivity),Nat.cast_add,Nat.cast_one]
  simpa using real_term (f := 1) (m := 0) (b := 0) pos h (by simp) (by simpa using cap :
    j^k ≤ c^k*(n^(k+1)*1^0))

theorem small_fault_range {C : ℕ}
    (h : (f : ℝ) ≤ C * (n : ℝ)^a) (ha : a*k = (i : ℝ)) :
    f^k ≤ C^k * n^i := by
  have le := pow_le_pow_left₀ (Nat.cast_nonneg _) h k
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),ha,Real.rpow_natCast] at le
  exact_mod_cast le

noncomputable def oddSum (n f : ℝ) (k : ℕ) :=
  n^(1+1/(k : ℝ)) + n^(1+1/((k : ℝ)+2))*f^((k : ℝ)/(k+2)) +
    n^(1+1/((k : ℝ)+1))*f^(1/2 : ℝ) + n*f

theorem odd_bound (cap : Odd.Size n f (2*h+1) (h+1) c j) :
    (j : ℝ) ≤ c * oddSum n f (2*h+1) := by
  let k := 2*h+1
  let A := (n : ℝ)^(1+1/(k : ℝ))
  let B := (n : ℝ)^(1+1/((k : ℝ)+2))*(f : ℝ)^((k : ℝ)/(k+2))
  let C := (n : ℝ)^(1+1/((k : ℝ)+1))*(f : ℝ)^(1/2 : ℝ)
  let D := (n : ℝ)*f
  have pa : 0 ≤ A := by unfold A; positivity
  have pb : 0 ≤ B := by unfold B; positivity
  have pc : 0 ≤ C := by unfold C; positivity
  have pd : 0 ≤ D := by unfold D; positivity
  have bound : A ≤ A+B+C+D ∧ B ≤ A+B+C+D ∧ C ≤ A+B+C+D ∧ D ≤ A+B+C+D :=
    by constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]
  change Odd.Size n f k (h+1) c j at cap
  change (j : ℝ) ≤ c*(A+B+C+D)
  rcases cap with h1|h2|h3|h4
  · exact (real_base (by unfold k; omega) h1).trans
      (mul_le_mul_of_nonneg_left bound.1 (Nat.cast_nonneg _))
  · have p : 0 < (k : ℝ)+2 := by positivity
    have eq : (1+1/((k : ℝ)+2))*(↑(k+2 : ℕ) : ℝ) = (↑(k+3 : ℕ) : ℝ) := by
      push_cast
      rw [add_mul,div_mul_cancel₀ _ p.ne']; ring
    have eq' : ((k : ℝ)/(k+2))*(↑(k+2 : ℕ) : ℝ) = k := by
      push_cast; rw [div_mul_cancel₀ _ p.ne']
    exact (real_term (by omega) eq eq' h2).trans
      (mul_le_mul_of_nonneg_left bound.2.1 (Nat.cast_nonneg _))
  · have p : 0 < (k : ℝ)+1 := by positivity
    have eq : (1+1/((k : ℝ)+1))*(↑(k+1 : ℕ) : ℝ) = (↑(k+2 : ℕ) : ℝ) := by
      push_cast
      rw [add_mul,div_mul_cancel₀ _ p.ne']; ring
    have eq' : (1/2 : ℝ)*(↑(k+1 : ℕ) : ℝ) = (↑(h+1 : ℕ) : ℝ) := by
      unfold k; push_cast; ring
    exact (real_term (by omega) eq eq' h3).trans
      (mul_le_mul_of_nonneg_left bound.2.2.1 (Nat.cast_nonneg _))
  · have le : (j : ℝ) ≤ c*D := by unfold D; exact_mod_cast h4
    exact le.trans (mul_le_mul_of_nonneg_left bound.2.2.2 (Nat.cast_nonneg _))

end EpicFail.Bounds
