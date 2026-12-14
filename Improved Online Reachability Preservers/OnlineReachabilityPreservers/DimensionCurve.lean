import OnlineReachabilityPreservers.DimensionPeak

/-! The continuous lower bound agrees with the integer envelope at
every dimension change, including the breakpoints accumulating at p=n². -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real
variable {x y : ℝ} {n p k B h : ℕ}

noncomputable def curve (x y : ℝ) := (2*x-y)^2 / (4*x+2*y)

theorem difference (x y : ℝ) (h : ℕ) :
    (4*x+2*y)*gain x y h - (2*x-y)^2 =
      (2*y-h*(2*x-y))*(((h:ℝ)+1)*(2*x-y)-2*y)/(((h:ℝ)+1)*(h+2)) := by
  unfold gain
  field_simp
  ring

theorem Peak.sharp (opt : Peak x y h) (xy : x ≤ y) (gap : y < 2*x) :
    curve x y ≤ gain x y h ∧ (curve x y = gain x y h ↔
      h*(2*x-y) = 2*y ∨ ((h:ℝ)+1)*(2*x-y) = 2*y) := by
  have pos : 0 < 4*x+2*y := by linarith
  have den : 0 < ((h:ℝ)+1)*(h+2) := by positivity
  unfold curve
  rw [div_le_iff₀ pos,div_eq_iff pos.ne',mul_comm (gain x y h)]
  constructor
  · apply sub_nonneg.mp
    rw [difference]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr opt.2.1) (sub_nonneg.mpr opt.2.2)) den.le
  rw [eq_comm,← sub_eq_zero,difference,div_eq_zero_iff,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  simp only [den.ne',or_false,eq_comm (a:=2*y) (b:=(h:ℝ)*(2*x-y))]

theorem lower (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p k B)
    (xy : log n ≤ log p) (gap : log p < 2*log n) :
    (p:ℝ)*exp (curve (log n) (log p)) ≤ 8*(B:ℝ) := by
  have opt := pick xy gap
  have bound := log_bound hn hp full opt.1
  have pos : 0 < B := lt_of_lt_of_le hn ((le_max_left ..).trans (full.dense hn hp))
  rw [← exp_log (by positivity : 0 < 8*(B:ℝ)),← exp_log (by positivity : 0 < (p:ℝ))] -- avoid changing the logarithm below
  rw [log_exp,← exp_add,exp_le_exp]
  exact le_trans (add_le_add_right (opt.sharp xy gap).1 _) bound

end OnlineReachabilityPreservers.Comparison.Box
