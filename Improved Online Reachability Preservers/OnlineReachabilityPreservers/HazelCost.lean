import OnlineReachabilityPreservers.HazelPrice

/-! A single full-four witness for the old loss and the smaller new powers in Lemma 39. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hazel
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Comparison Real
noncomputable section

def cost (n p : ℕ) : ℝ :=
  min (Cedar.cost n p) (max 1 (exp (price (log n) (log p))))

variable {n p B : ℕ}

theorem ranges (hn : 0 < n) (hp : 0 < p) :
    1 ≤ cost n p ∧ cost n p ≤ Cedar.cost n p ∧
    (p ≤ n → cost n p ≤ (n:ℝ)^(402/4375:ℝ)) ∧
    (n ≤ p → cost n p ≤ (p:ℝ)^(10627/100000:ℝ)) := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have b : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have u := zero_lt_one.trans_le a
  have v := zero_lt_one.trans_le b
  refine ⟨le_min ((Cedar.ranges hn hp).1) (le_max_left ..),min_le_left ..,?_,?_⟩
  · exact fun e => (min_le_left ..).trans ((Cedar.ranges hn hp).2.2.1 e)
  intro e
  apply min_le_of_right_le
  apply max_le (one_le_rpow b (by norm_num))
  rw [rpow_def_of_pos v,mul_comm,exp_le_exp]
  exact right (log_nonneg a) (log_le_log u (Nat.cast_le.mpr e))

theorem rate {b : ℝ} (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B)
    (lo : 14017/20000 ≤ b) (hi : b ≤ 1) :
    onlineRate (3/4) b n p ≤ exp (price (log n) (log p)) * (7077888*(B:ℝ)) := by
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
    log_mul (exp_pos _).ne' (by positivity),log_exp,price]
  linarith only [estimate hn hp full]

end

end OnlineReachabilityPreservers.Hazel
