import OnlineReachabilityPreservers.DimensionOutput
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility

/-! A feasible infinite sequence on which the new loss saves a power
over the previous estimate. This compares upper bounds on the ratio. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
open Real
variable {t k : ℕ}

theorem feasible (ht : 4 ≤ t) (k : ℕ) :
    ∃ rows : Family (t^2) (t^3), LiteralHalf k rows := by
  have room : t^3 ≤ (t^2)^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    exact (Nat.mul_le_mul_left (t^3) ht).trans_eq (by ring)
  obtain ⟨rows,inj,ok,all⟩ := (literal_full_all_feasible_iff (n := t^2) (p := t^3)).mpr
    (room.trans ((le_max_right ..).trans (Nat.le_add_left ..)))
  exact ⟨rows,inj,ok,fun j _ b _ => (all j).false b⟩

theorem previous (ht : 1 ≤ t) (four : 4 ≤ k) :
    Band.loss k (t^2) (t^3) = (t:ℝ)^(3483/12500:ℝ) := by
  have u : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have v := zero_lt_one.trans_le u
  have z := log_nonneg u
  have w : (t:ℝ)^2 ≤ (t:ℝ)^3 := pow_le_pow_right₀ u (by decide)
  have s := (Band.range four).1
  simp only [Band.loss,halfFullLoss,Band.factor,Nat.cast_pow,max_eq_right w,min_eq_left w]
  have first : ((t:ℝ)^2)^(3483/25000:ℝ) = (t:ℝ)^(3483/12500:ℝ) := by
    rw [rpow_def_of_pos (by positivity),rpow_def_of_pos v,log_pow]
    norm_num
    ring_nf
  rw [first,min_assoc]
  apply min_eq_left
  refine le_min ?_ (le_min ?_ ?_)
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow v]
    try rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),
      log_rpow (by positivity),log_div (by positivity) (by positivity)]
    try rw [log_rpow (by positivity)]
    norm_num [log_pow,Band.exponent]
    nlinarith [mul_le_mul_of_nonneg_right s z]

theorem saving (ht : 4 ≤ t) (four : 4 ≤ k) :
    (t:ℝ)^(1/20:ℝ)*loss k (t^2) (t^3) ≤ Band.loss k (t^2) (t^3) := by
  have u : 1 ≤ t := by omega
  have a : 1 ≤ (t:ℝ) := by exact_mod_cast u
  have b := zero_lt_one.trans_le a
  have lo : t^2 ≤ t^3 := Nat.pow_le_pow_right u (by decide)
  have hi : t^3 ≤ (t^2)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right u (by decide)
  have fit := (optimal (by positivity) lo hi).2.2 6
  rw [loss,ite_eq_left ⟨lo,hi⟩,previous u four]
  refine (mul_le_mul_of_nonneg_left ((min_le_right ..).trans fit) (by positivity)).trans ?_
  simp only [price,overhead,gain,Nat.cast_pow,log_pow,Nat.cast_ofNat,rpow_def_of_pos b,← exp_add]
  apply exp_le_exp.mpr
  linarith [log_nonneg a]
end OnlineReachabilityPreservers.Comparison.Box
