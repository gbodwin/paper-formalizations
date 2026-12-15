import OnlineReachabilityPreservers.ElmRectangle

/-! The transposed lower envelope with the same absolute constant. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Comparison Real
variable {n p B : ℕ}
noncomputable def floorLog (X Y : ℝ) := min (2/7*X + Y) (X + Y/6)

theorem floor_bound (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B) :
    floorLog (log (n:ℝ)) (log (p:ℝ)) ≤ log (7077888*(B:ℝ)) := by
  obtain ⟨q,hq,_,_,size,high⟩ := select hn hp full
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have b0 : 0 < (B:ℝ) := by exact_mod_cast (hn.trans_le ((le_max_left ..).trans (full.dense hn hp)))
  have bound := log_le_log (mul_pos n0 p0)
    (show (n:ℝ)*p ≤ 4*q^5*(B:ℝ) by exact_mod_cast size)
  have c := log_le_log (show (0:ℝ)<4*6^5 by norm_num) (show (4:ℝ)*6^5 ≤ 7077888 by norm_num)
  rw [log_mul n0.ne' p0.ne',log_mul (by positivity) b0.ne',log_mul (by norm_num) (by positivity),log_pow] at bound
  rw [log_mul (by norm_num) (by norm_num),log_pow] at c
  rw [log_mul (by norm_num) b0.ne',floorLog]
  rcases high with h|h
  · have d := log_le_log (by positivity : 0 < (q:ℝ)^7)
      (show (q:ℝ)^7 ≤ 6^7*(n:ℝ) by exact_mod_cast h)
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at d
    apply min_le_of_left_le
    push_cast at *
    linarith only [d,c,bound]
  have d := log_le_log (by positivity : 0 < (q:ℝ)^6)
    (show (q:ℝ)^6 ≤ 6^6*(p:ℝ) by exact_mod_cast h)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at d
  apply min_le_of_right_le
  push_cast at *
  linarith only [d,c,bound]

end OnlineReachabilityPreservers.Elm
