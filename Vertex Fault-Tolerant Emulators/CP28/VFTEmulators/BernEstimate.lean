import VFTEmulators.BernScale
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {r t : ℕ}
theorem logBound (hr : 1 ≤ r) :
    Real.log (vertices (2^r)) ≤ 9*r := by
  have m : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have b : ((2:ℝ)^r)^2+1 ≤ 2^(2*r+1) := by
    rw [pow_succ (2:ℝ) (2*r),mul_comm (2:ℕ) r,pow_mul]
    linarith only [one_le_pow₀ (n:=2) m]
  unfold vertices
  push_cast
  rw [Real.log_pow]
  have h := Real.log_le_log (by positivity) b
  rw [Real.log_pow] at h
  have p := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr
  push_cast at h ⊢
  nlinarith
theorem validRate (t : ℕ) : 0 ≤ rate (vertices t) (family t).d := by
  have h1 : (1:ℝ) ≤ vertices t := by
    exact_mod_cast (show 1 ≤ (t^2+1)^3 from Nat.pow_pos (by omega))
  have := Real.log_nonneg h1
  unfold rate;positivity

theorem estimate (ht : 1 ≤ t) (hlog : Real.log (vertices t) ≤ 9*r) :
    ((t:ℝ)+1)^2*rate (vertices t) (family t).d ≤ 432*r/(t:ℝ) := by
  have hp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have nn : (0:ℝ) < vertices t := by unfold vertices;positivity
  have tp : (0:ℝ) < t := by linarith
  have tail : ((t:ℝ)+1)^2 ≤ 4*(t:ℝ)^2 := by nlinarith
  unfold rate;rw [← mul_div_assoc]
  apply (div_le_div_iff₀ nn tp).mpr
  apply le_trans (b := 4*(t:ℝ)^2 * (12 * (family t).d * (9*(r:ℝ))) * t)
  · have hp1 := Real.log_nonneg (show (1:ℝ) ≤ vertices t by
      exact_mod_cast (show 1 ≤ (t^2+1)^3 from Nat.pow_pos (by omega)))
    gcongr
  rw [dval,vertices]
  push_cast
  have sq : ((t:ℝ)^2)^2 ≤ ((t:ℝ)^2+1)^2 := by gcongr;linarith
  nlinarith only [mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ 432*r*((t:ℝ)^2+1) by positivity)]
theorem small (hr : 16 ≤ r) : 432*(r:ℝ)/((2^r:ℕ):ℝ) ≤ 1/4 := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((2^r:ℕ):ℝ))).mpr
  have h1 : (1728:ℝ)*r ≤ ((2^r:ℕ):ℝ) := by exact_mod_cast expRatio hr
  linarith

end
end VFTEmulators.Bern
