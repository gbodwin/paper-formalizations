import OnlineReachabilityPreservers.ZoneGlintCost

/-! Compare the online rate with a single indexed full-four maximum. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}

theorem rate {b : ℝ} (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B)
    (lo : 14017/20000 ≤ b) (hi : b ≤ 1) :
    onlineRate (3/4) b n p ≤ exp (charge (log n) (log p)) * (7077888*(B:ℝ)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have bp : 0 < (B:ℝ) := by exact_mod_cast (hn.trans_le ((le_max_left ..).trans (full.dense hn hp)))
  have ub : onlineRate (3/4) b n p ≤ exp (Cedar.upper (log n) (log p)) := by
    unfold onlineRate Cedar.upper
    refine max_le ((log_le_iff_le_exp np).mp (le_max_of_le_left (le_max_left ..)))
      (max_le ?_ (max_le ?_ ((log_le_iff_le_exp pp).mp (le_max_of_le_left (le_max_right ..)))))
    · rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
        log_rpow np,log_rpow pp]
      apply le_max_of_le_right
      apply le_max_of_le_left
      linarith
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_rpow np,log_rpow pp]
    rcases le_total (log p) (2*log n) with d|d
    · apply le_max_of_le_right
      apply le_max_of_le_right
      linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr d)]
    apply le_max_of_le_left
    apply le_max_of_le_right
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr d)]
  apply ub.trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,
    log_mul (exp_pos _).ne' (by positivity),log_exp]
  exact combined (log_nonneg (by exact_mod_cast hn)) (log_nonneg (by exact_mod_cast hp)) (above hn hp full)

end
end OnlineReachabilityPreservers.FourFrontier
