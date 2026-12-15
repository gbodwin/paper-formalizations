import OnlineReachabilityPreservers.BirchScore

/-! Propagate an exact small-degree calculation to large degrees. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
open Larch

theorem scaled (q a d : ℕ) (le : a ≤ d) :
    (a : ℝ)*rate q a ^ q ≤ (d : ℝ)*rate q d ^ q := by
  induction d, le using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    let x := (d+1 : ℝ)*q+1
    have big : 1 ≤ x := by unfold x; exact le_add_of_nonneg_left (by positivity)
    have pos : 0 < x := by linarith
    have low : -2 ≤ -1/x := (le_div_iff₀ pos).mpr (by linarith)
    have next : (d : ℝ) ≤ (d+1 : ℝ)*(1 + -1/x)^q := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_add_mul_le_pow low q) (by positivity))
      field_simp
      unfold x
      linarith
    have eq : (d+1 : ℝ)*q / ((d+1 : ℝ)*q+1) = 1 + -1/x := by
      unfold x
      field_simp
      ring
    rw [rate_succ,eq,mul_pow,Nat.cast_succ]
    refine ih.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right next (pow_nonneg (rate_nonneg ..) _)

theorem propagate {q a d b : ℕ} (pos : 0 < d) (pq : q ≠ 0) (le : a ≤ d)
    (start : (d : ℝ)*61^q ≤ (b : ℝ)^q*((a : ℝ)*rate q a ^ q)) :
    61 ≤ (b : ℝ)*rate q d := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg (by positivity) (rate_nonneg ..)) pq).mp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by exact_mod_cast pos)
  calc
    _ ≤ (b : ℝ)^q*((d : ℝ)*rate q d ^ q) :=
      start.trans (mul_le_mul_of_nonneg_left (scaled q a d le) (by positivity))
    _ = _ := by rw [mul_pow]; ring

theorem twelve : 61 ≤ 100*rate 11 120 := by
  simpa only [Nat.cast_ofNat] using
    (propagate (q := 11) (b := 100) (a := 5) (d := 120) (by decide) (by decide) (by decide)
      (by norm_num [rate_succ,rate_zero]))

theorem fourteen : 61 ≤ 100*rate 13 330 := by
  simpa only [Nat.cast_ofNat] using
    (propagate (q := 13) (b := 100) (a := 5) (d := 330) (by decide) (by decide) (by decide)
      (by norm_num [rate_succ,rate_zero]))

theorem sixteen : 61 ≤ 100*rate 15 880 := by
  simpa only [Nat.cast_ofNat] using
    (propagate (q := 15) (b := 100) (a := 5) (d := 880) (by decide) (by decide) (by decide)
      (by norm_num [rate_succ,rate_zero]))

theorem robust_twelve : 61 ≤ 96*rate 11 72 := by
  simpa only [Nat.cast_ofNat] using
    (propagate (q := 11) (b := 96) (a := 5) (d := 72) (by decide) (by decide) (by decide)
      (by norm_num [rate_succ,rate_zero]))

theorem robust_fourteen : 61 ≤ 96*rate 13 192 := by
  simpa only [Nat.cast_ofNat] using
    (propagate (q := 13) (b := 96) (a := 5) (d := 192) (by decide) (by decide) (by decide)
      (by norm_num [rate_succ,rate_zero]))

theorem robust_sixteen : 61 ≤ 96*rate 15 480 := by
  simpa only [Nat.cast_ofNat] using
    (propagate (q := 15) (b := 96) (a := 5) (d := 480) (by decide) (by decide) (by decide)
      (by norm_num [rate_succ,rate_zero]))

end OnlineReachabilityPreservers.Birch
