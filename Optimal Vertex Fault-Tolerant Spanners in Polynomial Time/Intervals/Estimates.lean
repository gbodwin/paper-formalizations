import Intervals.Factorial
import Intervals.Window
noncomputable section
namespace PolynomialVFT.Interval
open Real
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem log_prod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    log (↑(a*b:ℕ) : ℝ) = log a + log b := by
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

theorem lo_estimate (m : ℕ) : 557*m*log 2 - 75 ≤ lo (420*m) := by
  have cmp := Nat.cast_le (α:=ℝ) |>.mpr (show (2^558 * 210^210 * 140^140 * 84^84 : ℕ) ≤ 420^420 * 14^14 by decide)
  have h := log_le_log (by positivity) cmp
  repeat rw [log_prod (by decide) (by decide)] at h
  simp only [Nat.cast_pow,log_pow] at h
  push_cast at h
  have hx := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)
  have ht := mul_le_mul_of_nonneg_left two_log.1 (Nat.cast_nonneg (α:=ℝ) m)
  have h420 := (estimate 420 m (by decide)).1
  have h14 := (estimate 14 m (by decide)).1
  have h210 := (estimate 210 m (by decide)).2
  have h140 := (estimate 140 m (by decide)).2
  have h84 := (estimate 84 m (by decide)).2
  unfold lo lower
  dsimp only
  rw [Nat.div_one]
  rw [show 420*m/30 = 14*m by rw [show 420*m = 30*(14*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/2 = 210*m by rw [show 420*m = 2*(210*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/3 = 140*m by rw [show 420*m = 3*(140*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/5 = 84*m by rw [show 420*m = 5*(84*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  unfold line at h420 h14 h210 h140 h84
  push_cast at h420 h14 h210 h140 h84
  linarith only [hx,ht,Nat.cast_nonneg (α:=ℝ) m,h420, h14, h210, h140, h84]

theorem hi_estimate (m : ℕ) : hi (420*m) ≤ 540*m*log 2 + 125 := by
  have cmp := Nat.cast_le (α:=ℝ) |>.mpr (show (420^420 * 42^42 * 30^30 * 20^20 * 14^14 : ℕ) ≤ 2^539 * 210^210 * 140^140 * 84^84 * 60^60 * 21^21 * 10^10 * 1^1 by decide)
  have h := log_le_log (by positivity) cmp
  repeat rw [log_prod (by decide) (by decide)] at h
  simp only [Nat.cast_pow,log_pow] at h
  push_cast at h
  have hx := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)
  have ht := mul_le_mul_of_nonneg_left two_log.1 (Nat.cast_nonneg (α:=ℝ) m)
  have h420 := (estimate 420 m (by decide)).2
  have h42 := (estimate 42 m (by decide)).2
  have h30 := (estimate 30 m (by decide)).2
  have h20 := (estimate 20 m (by decide)).2
  have h14 := (estimate 14 m (by decide)).2
  have h210 := (estimate 210 m (by decide)).1
  have h140 := (estimate 140 m (by decide)).1
  have h84 := (estimate 84 m (by decide)).1
  have h60 := (estimate 60 m (by decide)).1
  have h21 := (estimate 21 m (by decide)).1
  have h10 := (estimate 10 m (by decide)).1
  have h1 := (estimate 1 m (by decide)).1
  unfold hi upper
  dsimp only
  rw [Nat.div_one]
  rw [show 420*m/10 = 42*m by rw [show 420*m = 10*(42*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/14 = 30*m by rw [show 420*m = 14*(30*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/21 = 20*m by rw [show 420*m = 21*(20*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/30 = 14*m by rw [show 420*m = 30*(14*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/2 = 210*m by rw [show 420*m = 2*(210*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/3 = 140*m by rw [show 420*m = 3*(140*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/5 = 84*m by rw [show 420*m = 5*(84*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/7 = 60*m by rw [show 420*m = 7*(60*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/20 = 21*m by rw [show 420*m = 20*(21*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/42 = 10*m by rw [show 420*m = 42*(10*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  rw [show 420*m/420 = 1*m by rw [show 420*m = 420*(1*m) by ring,Nat.mul_div_cancel_left _ (by decide)]]
  unfold line at h420 h42 h30 h20 h14 h210 h140 h84 h60 h21 h10 h1
  push_cast at h420 h42 h30 h20 h14 h210 h140 h84 h60 h21 h10 h1
  rw [log_one] at h1
  rw [log_one] at hx
  linarith only [hx,ht,Nat.cast_nonneg (α:=ℝ) m,h420, h42, h30, h20, h14, h210, h140, h84, h60, h21, h10, h1]

end PolynomialVFT.Interval
