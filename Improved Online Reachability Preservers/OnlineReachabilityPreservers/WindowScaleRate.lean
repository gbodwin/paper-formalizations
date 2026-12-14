import OnlineReachabilityPreservers.WindowScaleLinear

/-! Convert the comparison on logarithms to the two explicit losses.
Here x is the larger budget, y the smaller. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Band
open Real
variable {k : ℕ} {x y z a b n p : ℝ}

noncomputable def factor (k : ℕ) (x y : ℝ) : ℝ :=
  min (x^(exponent k)) (x^(5983/20000-slope k)*(x/y)^(4017/10000:ℝ))

theorem one (four : 4 ≤ k) (hy : 1 ≤ y) (le : y ≤ x) : 1 ≤ factor k x y := by
  obtain ⟨s,e⟩ := range four
  exact le_min (one_le_rpow (hy.trans le) e) (one_le_mul_of_one_le_of_one_le
    (one_le_rpow (hy.trans le) (by linarith))
    (one_le_rpow ((one_le_div (by linarith : 0 < y)).mpr le) (by norm_num)))

theorem compare (four : 4 ≤ k) (hy : 1 ≤ y) (le : y ≤ x) (xz : x ≤ z)
    (lattice : x^(2/3:ℝ)*y^(1/2:ℝ) ≤ z) (field : x^(slope k)*y ≤ z) :
    max (log x) (14017/20000*log x+5983/10000*log y) ≤ log (factor k x y*z) := by
  have yp : 0 < y := zero_lt_one.trans_le hy
  have xp := yp.trans_le le
  have zp := xp.trans_le xz
  have first := log_le_log (by positivity) lattice
  have second := log_le_log (by positivity) field
  rw [log_mul (by positivity) (by positivity),log_rpow xp,log_rpow yp] at first
  rw [log_mul (by positivity) yp.ne',log_rpow xp] at second
  have f := one four hy le
  rw [log_mul (zero_lt_one.trans_le f).ne' zp.ne']
  refine max_le ((log_le_log xp xz).trans (le_add_of_nonneg_left (log_nonneg f))) ?_
  apply (interpolate first second).trans
  apply add_le_add_left
  unfold factor
  rcases le_total (x^(exponent k)) (x^(5983/20000-slope k)*(x/y)^(4017/10000:ℝ)) with h|h
  · rw [min_eq_left h,log_rpow xp]
    exact min_le_left ..
  rw [min_eq_right h,log_mul (by positivity) (by positivity),log_rpow xp,
    log_rpow (div_pos xp yp),log_div xp.ne' yp.ne']
  exact min_le_right ..

theorem rate (four : 4 ≤ k) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (al : 27/37 ≤ a) (au : a ≤ 1) (bl : 14017/20000 ≤ b) (bu : b ≤ 1)
    (xz : max n p ≤ z)
    (lattice : (max n p)^(2/3:ℝ)*(min n p)^(1/2:ℝ) ≤ z)
    (field : (max n p)^(slope k)*min n p ≤ z) :
    onlineRate a b n p ≤ factor k (max n p) (min n p)*z := by
  have np := zero_lt_one.trans_le hn
  have pp := zero_lt_one.trans_le hp
  have zp := (np.trans_le (le_max_left n p)).trans_le xz
  have h := compare four (le_min hn hp) min_le_max xz lattice field
  have hi : log (max n p) = max (log n) (log p) := by
    rcases le_total n p with e|e
    · rw [max_eq_right e,max_eq_right (log_le_log np e)]
    rw [max_eq_left e,max_eq_left (log_le_log pp e)]
  have lo : log (min n p) = min (log n) (log p) := by
    rcases le_total n p with e|e
    · rw [min_eq_left e,min_eq_left (log_le_log np e)]
    rw [min_eq_right e,min_eq_right (log_le_log pp e)]
  rw [hi,lo] at h
  have f := one four (le_min hn hp) min_le_max
  have tp := mul_pos (zero_lt_one.trans_le f) zp
  have both := xz.trans (le_mul_of_one_le_left zp.le f)
  refine max_le ((le_max_left ..).trans both) (max_le ?_ (max_le ?_ ((le_max_right ..).trans both)))
  · apply (log_le_log_iff (by positivity) tp).mp
    rw [log_mul (by positivity) (by positivity),log_rpow np,log_rpow pp]
    exact (sorted (x:=log n) (y:=log p) (by linarith) au).trans h
  apply (log_le_log_iff (by positivity) tp).mp
  rw [log_mul (by positivity) (by positivity),log_rpow np,log_rpow pp,add_comm]
  rw [max_comm (log n),min_comm (log n)] at h
  exact (sorted bl bu).trans h

end OnlineReachabilityPreservers.Comparison.Band
