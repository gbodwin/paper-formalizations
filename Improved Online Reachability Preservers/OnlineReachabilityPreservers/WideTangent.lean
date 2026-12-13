import Mathlib.Analysis.MeanInequalities

/-! A seventh-power comparison for the length cut. The factor 16 pays
for a fourfold row interval. The seventh powers of 33 and 32 pay
for the simultaneous change in the vertex budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Wide

private theorem weighted {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (le : z^7 ≤ u^5*v^2) : 7*z ≤ 5*u+2*v := by
  have bound := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 5/7) (by norm_num : (0:ℝ) ≤ 2/7) hu hv (by norm_num)
  have hz : z ≤ u^(5/7:ℝ)*v^(2/7:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hu,← Real.rpow_mul_natCast hv]
    norm_num
    exact le
  linarith

theorem tangent {T M p a : ℕ} (le : 32^7*T^7*p^2 ≤ 16*33^7*M^7*a^2) :
    525*T*p ≤ 245*M*p+2058*M*a := by
  have upper : (75*T*p)^7 ≤ (49*M*p)^5*(1029*M*a)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32^7 by positivity)
    calc
      _ = (75^7*p^5)*(32^7*T^7*p^2) := by ring
      _ ≤ (75^7*p^5)*(16*33^7*M^7*a^2) := Nat.mul_le_mul_left _ le
      _ = (75^7*16*33^7)*(p^5*M^7*a^2) := by ring
      _ ≤ (32^7*49^5*1029^2)*(p^5*M^7*a^2) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have h : 7*(75*T*p) ≤ 5*(49*M*p)+2*(1029*M*a) := by
    exact_mod_cast weighted (u := ↑(49*M*p)) (v := ↑(1029*M*a)) (z := ↑(75*T*p))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast upper)
  linarith

end OnlineReachabilityPreservers.Wide
