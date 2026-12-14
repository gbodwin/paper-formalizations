import OnlineReachabilityPreservers.DimensionBound

/-! Logarithmic gain over a linear number of incidences in p paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real
variable {n p k B h : ℕ}

noncomputable def gain (x y : ℝ) (h : ℕ) :=
  ((2*x-y)*(h+1)-y)/(((h:ℝ)+1)*(h+2))

theorem gain_eq (x y : ℝ) (h : ℕ) :
    y + gain x y h = 2/((h:ℝ)+2)*x + h/((h:ℝ)+1)*y := by
  unfold gain
  field_simp
  ring

theorem log_bound (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p k B) (pos : 0 < h) :
    log p + gain (log n) (log p) h ≤ log (8*(B:ℝ)) := by
  have bn : 0 < B := lt_of_lt_of_le hn ((le_max_left ..).trans (full.dense hn hp))
  have r : (n:ℝ)^(2*h+2)*(p:ℝ)^(h*(h+2)) ≤ (8*(B:ℝ))^((h+1)*(h+2)) := by
    exact_mod_cast power hn hp full pos
  have a := log_le_log (by positivity) r
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at a
  push_cast at a
  rw [gain,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [a]

theorem rate (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p k B) (pos : 0 < h) :
    (n:ℝ)^(2/((h:ℝ)+2)) * (p:ℝ)^((h:ℝ)/(h+1)) ≤ 8*(B:ℝ) := by
  have bn : 0 < B := lt_of_lt_of_le hn ((le_max_left ..).trans (full.dense hn hp))
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),log_rpow (by positivity),
    ← gain_eq]
  exact log_bound hn hp full pos

end OnlineReachabilityPreservers.Comparison.Box
