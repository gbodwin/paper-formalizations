import Intervals.Weights

noncomputable section
namespace PolynomialVFT.Interval
open Real

theorem two_log : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem one_step {x : ℝ} (hx : 0 < x) :
    x * (log (x+1)-log x) ≤ 1 ∧ 1 ≤ (x+1) * (log (x+1)-log x) := by
  have ht : 0 < x+1 := by linarith
  have hl := log_le_sub_one_of_pos (div_pos ht hx)
  have hu := log_le_sub_one_of_pos (div_pos hx ht)
  rw [log_div ht.ne' hx.ne',le_sub_iff_add_le] at hl
  rw [log_div hx.ne' ht.ne',le_sub_iff_add_le] at hu
  constructor <;> nlinarith only [(le_div_iff₀ hx).mp hl,(le_div_iff₀ ht).mp hu]

theorem factorial (n : ℕ) :
    n * (log n - 1) ≤ F n ∧ F n ≤ n * (log n - 1) + (1 + log n) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      norm_num [F]
    have ht := one_step (show 0 < (n:ℝ) by positivity)
    have he : F (n+1) = F n + log ((n:ℝ)+1) := by
      simp only [F,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      rw [log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),add_comm]
    rw [he,Nat.cast_succ]
    constructor <;> nlinarith only [ht.1,ht.2,ih.1,ih.2]

def line (c m : ℕ) := (c:ℝ)*m*(log c+log m-1)

theorem estimate (c m : ℕ) (hc : c ≤ 420) :
    line c m ≤ F (c*m) ∧ F (c*m) ≤ line c m + 25 + m/1000 := by
  by_cases hz : c = 0 ∨ m = 0
  · rcases hz with h|h <;> simp [h,line,F]; positivity
  push Not at hz
  obtain ⟨hc0,hm0⟩ := hz
  have ha := factorial (c*m)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at ha
  refine ⟨ha.1,ha.2.trans ?_⟩
  have h := log_le_sub_one_of_pos (show 0 < (c:ℝ)*m/2^24 by positivity)
  rw [log_div (by positivity) (by norm_num),log_mul (by positivity) (by positivity),log_pow] at h
  norm_num at h
  unfold line
  have hu : (c:ℝ) ≤ 420 := by exact_mod_cast hc
  linarith only [h,two_log.2,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m]

end PolynomialVFT.Interval
