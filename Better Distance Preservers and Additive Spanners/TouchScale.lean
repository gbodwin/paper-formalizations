import InitRate
namespace Better.Balls
open Real

def liftWidth (e : ℕ) := (e*e.sqrt).sqrt+1
def contactScale (a b e : ℕ) := (2*2^a)*(b^2*e*liftWidth e)

theorem lift_limits {e : ℕ} (he : 0 < e) :
    e^2 ≤ 4*e.sqrt*(liftWidth e)^2 ∧ (liftWidth e)^4 ≤ 16*e^3 := by
  have sp : 1 ≤ e.sqrt := Nat.le_sqrt.mpr (by simpa using (show 1 ≤ e from he))
  have mp : 0 < e*e.sqrt := Nat.mul_pos he sp
  have r : e ≤ 4*e.sqrt^2 := by nlinarith [Nat.lt_succ_sqrt' e]
  have hi : (liftWidth e)^2 ≤ 4*(e*e.sqrt) := by
    unfold liftWidth
    generalize e*e.sqrt = m at *
    nlinarith [Nat.sqrt_le m,Nat.le_self_pow (by decide : 2 ≠ 0) m.sqrt]
  constructor
  · calc
      _ = e*e := sq _
      _ ≤ e*(4*e.sqrt^2) := Nat.mul_le_mul_left _ r
      _ = 4*e.sqrt*(e*e.sqrt) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' _).le
  · calc
      _ = ((liftWidth e)^2)^2 := by ring
      _ ≤ (4*(e*e.sqrt))^2 := Nat.pow_le_pow_left hi _
      _ = 16*e^2*(e.sqrt*e.sqrt) := by ring
      _ ≤ 16*e^2*e := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
      _ = _ := by ring

theorem contact_scale (a b e : ℕ) (he : 0 < e) (small : e^2 ≤ b) :
    b^2*e ≤ contactScale a b e ∧
    4^a*b^5*e^4 ≤ guardScale b e*(contactScale a b e)^2 := by
  have low : e ≤ b^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) e).trans
    (small.trans (Nat.le_self_pow (by decide) _))
  unfold contactScale guardScale
  rw [ite_eq_left low]
  constructor
  · exact (Nat.le_mul_of_pos_right _ (show 0 < liftWidth e by unfold liftWidth; omega)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [show (4:ℕ)^a = (2^a)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl]
    convert Nat.mul_le_mul_left ((2^a)^2*b^5*e^2) (lift_limits he).1 using 1 <;> ring

theorem tight_real {m b e w : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ b) (he : 1 ≤ e) (wp : 0 < w)
    (lo : b^8*e ≤ 128^2*m^2) (hi : e^2 ≤ b) (cap : w^4 ≤ 16*e^3) :
    m^(1/512:ℝ)*(m^(3/7:ℝ)/(min e (m^(1/3:ℝ)))^(13/14:ℝ))*(b^2*e*w) ≤ 128^2*m := by
  have mp : 0 < m := by linarith
  have bp : 0 < b := by linarith
  have ep : 0 < e := by linarith
  have lp : 0 < min e (m^(1/3:ℝ)) := lt_min ep (by positivity)
  have h := (log_le_log_iff (by positivity) (by positivity)).mpr lo
  rw [log_mul (by positivity) ep.ne',log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h
  have i := (log_le_log_iff (by positivity) bp).mpr hi
  rw [log_pow] at i
  have j := (log_le_log_iff (by positivity) (by positivity)).mpr cap
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at j
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_mul (by positivity) wp.ne',
      log_mul (by positivity) ep.ne', log_mul (by positivity) mp.ne',
      log_rpow mp, log_rpow mp, log_rpow lp, log_pow, log_pow]
  have h128 : 0 ≤ log 128 := log_nonneg (by norm_num)
  have h16 : log 16 ≤ log 128 := log_le_log (by norm_num) (by norm_num)
  rcases le_total e (m^(1/3:ℝ)) with l|l
  · rw [min_eq_left l]
    norm_num at *
    linarith [log_nonneg hb,log_nonneg he]
  · rw [min_eq_right l,log_rpow mp]
    norm_num at *
    linarith [log_nonneg hb,log_nonneg he]
end Better.Balls
