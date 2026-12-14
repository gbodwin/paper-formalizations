import OnlineReachabilityPreservers.DimensionCurve

/-! Specialize the uniform online upper bound to path budgets between
the vertex budget and its square. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real
variable {x y a b n p : ℝ}

noncomputable def overhead (x y : ℝ) := 5983/20000*(2*x-y)

theorem gain_le (xy : x ≤ y) (gap : y ≤ 2*x) (h : ℕ) : gain x y h ≤ overhead x y := by
  unfold gain overhead
  rw [div_le_iff₀ (by positivity)]
  have hd := sub_nonneg.mpr gap
  have f : 4*(h:ℝ) ≤ ((h:ℝ)+1)*(h+2) := by nlinarith [sq_nonneg ((h:ℝ)-1)]
  linarith only [xy, hd, mul_le_mul_of_nonneg_left f hd,
    mul_nonneg hd (show 0 ≤ (h:ℝ) by positivity)]

theorem online (hn : 0 < n) (hp : 0 < p)
    (al : 27/37 ≤ a) (au : a ≤ 1) (bl : 14017/20000 ≤ b) (bu : b ≤ 1)
    (xy : log n ≤ log p) (gap : log p ≤ 2*log n) :
    onlineRate a b n p ≤ exp (log p + overhead (log n) (log p)) := by
  have linear : max (log n) (log p) ≤ log p + overhead (log n) (log p) := by
    rw [max_eq_right xy]
    unfold overhead
    linarith
  have bound {u v c : ℝ} (lo : 14017/20000 ≤ c) (hi : c ≤ 1)
      (mx : max u v = log p) (mn : min u v = log n) :
      c*u+(2-2*c)*v ≤ log p + overhead (log n) (log p) := by
    apply (Band.sorted lo hi).trans
    rw [mx,mn]
    refine max_le ((le_max_right ..).trans linear) ?_
    unfold overhead
    linarith
  refine max_le ((log_le_iff_le_exp hn).mp ((le_max_left ..).trans linear))
    (max_le ?_ (max_le ?_ ((log_le_iff_le_exp hp).mp ((le_max_right ..).trans linear))))
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_rpow hn,log_rpow hp]
    exact bound (by linarith) au (max_eq_right xy) (min_eq_left xy)
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hn,log_rpow hp,add_comm]
  exact bound bl bu (max_eq_left xy) (min_eq_right xy)

end OnlineReachabilityPreservers.Comparison.Box
