import Better
namespace Better.Balls
open Real
universe u

theorem medium_real {m b e : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ b) (he : 1 ≤ e)
    (lo : b^8*e ≤ 128^2*m^2) (hi : e ≤ b^2) :
    m^(1/112:ℝ)*(m^(3/7:ℝ)/(min e (m^(1/3:ℝ)))^(13/14:ℝ))*(b^2*e) ≤ 128*m := by
  have mp : 0 < m := by linarith
  have bp : 0 < b := by linarith
  have ep : 0 < e := by linarith
  have lp : 0 < min e (m^(1/3:ℝ)) := lt_min ep (by positivity)
  have h := (log_le_log_iff (by positivity) (by positivity)).mpr lo
  rw [log_mul (by positivity) ep.ne',log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h
  have i := (log_le_log_iff ep (by positivity)).mpr hi
  rw [log_pow] at i
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_mul (by positivity) ep.ne',
      log_mul (by positivity) mp.ne', log_rpow mp, log_rpow mp, log_rpow lp, log_pow]
  have h128 : 0 ≤ log 128 := log_nonneg (by norm_num)
  rcases le_total e (m^(1/3:ℝ)) with l|l
  · rw [min_eq_left l]
    norm_num at *
    linarith [log_nonneg hb,log_nonneg he]
  · rw [min_eq_right l,log_rpow mp]
    norm_num at *
    linarith [log_nonneg hb,log_nonneg he]

variable {b e m : ℕ}
def guardScale (b e : ℕ) := if e ≤ b^2 then b*e.sqrt else b*e

theorem volume_root (he : 0 < e) (vol : b^3*(b*e.sqrt) ≤ 64*m) :
    b^8*e ≤ 128^2*m^2 := by
  have s : 1 ≤ e.sqrt := Nat.le_sqrt.mpr (by simpa using (show 1 ≤ e from he))
  have h : e ≤ 4*e.sqrt^2 := by nlinarith [Nat.lt_succ_sqrt' e]
  exact (Nat.mul_le_mul_left _ h).trans (by
    convert Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left vol 2) using 1 <;> ring)

theorem guard_budget (hb : 0 < b) : Batch.{u} 72 e b (guardScale b e) := by
  unfold guardScale
  split
  · have h : e.sqrt^3 ≤ e^2 := by
      rw [pow_succ,sq e,sq e.sqrt]
      exact Nat.mul_le_mul (Nat.le_sqrt.mp le_rfl) (Nat.sqrt_le_self e)
    have bd : Batch.{u} 5 e b (b*e.sqrt) := batch_ce.{u} (Q := b*e.sqrt) hb (E := e) (by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ h)
    intro W inst G P p q r
    obtain ⟨J,sub,dist,cost⟩ := bd G P p q r
    exact ⟨J,sub,dist,cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))⟩
  · rename_i h
    exact batch_mixed hb (by rw [mul_pow]) (by
      rw [mul_pow,show e^3 = e*e^2 by ring]
      exact Nat.mul_le_mul_right _ (by omega))
end Better.Balls
