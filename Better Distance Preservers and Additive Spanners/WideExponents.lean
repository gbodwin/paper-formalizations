import WideGuard
namespace Better.Balls
open Real

/-- The two local terms are separately affordable throughout the middle interval.
The density fed to the internal construction is capped at m^(1/3). -/
theorem middle_terms {m b e q : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ b) (he : 1 ≤ e)
    (hq : 0 < q) (vol : b^12*e^2 ≤ 128^3*m^3) (width : q^3 ≤ e^2)
    (mid : b ≤ e^2) (hi : e ≤ b^2) :
    let l := min e (m^(1/3:ℝ))
    (m^(3/7:ℝ)/l^(9/7:ℝ) + m^(2/3:ℝ)/l^(17/6:ℝ))*(b^2*e*q) ≤ 256*m := by
  have mp : 0 < m := by linarith
  have bp : 0 < b := by linarith
  have ep : 0 < e := by linarith
  have lp : 0 < min e (m^(1/3:ℝ)) := lt_min ep (by positivity)
  have h := (log_le_log_iff (by positivity) (by positivity)).mpr vol
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at h
  have w := (log_le_log_iff (by positivity) (by positivity)).mpr width
  rw [log_pow,log_pow] at w
  have i := (log_le_log_iff bp (by positivity)).mpr mid
  have j := (log_le_log_iff ep (by positivity)).mpr hi
  rw [log_pow] at i j
  have h128 : 0 ≤ log 128 := log_nonneg (by norm_num)
  dsimp only
  rw [add_mul,show (256:ℝ)*m = 128*m+128*m by ring]
  apply add_le_add
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) hq.ne',log_mul (by positivity) ep.ne', log_mul (by positivity) mp.ne',
      log_rpow mp, log_rpow lp, log_pow]
    rcases le_total e (m^(1/3:ℝ)) with l|l
    · rw [min_eq_left l]
      norm_num at *
      linarith [log_nonneg hb, log_nonneg he, log_nonneg hm]
    · rw [min_eq_right l,log_rpow mp]
      norm_num at *
      linarith [log_nonneg hb, log_nonneg he, log_nonneg hm]

/-- Absorb the polynomial loss in the existing global dilation. -/
theorem local_slack {m N D a : ℕ} (ha : 0 < a) (hd : 0 < D) (size : m ≤ N)
    (dil : ∀ d : ℕ, d^a ≤ N → d ≤ D) : (m:ℝ)^(1/(a:ℝ)) ≤ 2*(D:ℝ) := by
  have lt : m < (D+1)^a := lt_of_not_ge (fun h =>
    Nat.not_succ_le_self D (dil (D+1) (h.trans size)))
  have lim : m ≤ (2*D)^a :=
    lt.le.trans (Nat.pow_le_pow_left (show D+1 ≤ 2*D by omega) _)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) ha.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ (by positivity),
    Real.rpow_one]
  exact_mod_cast lim
end Better.Balls
