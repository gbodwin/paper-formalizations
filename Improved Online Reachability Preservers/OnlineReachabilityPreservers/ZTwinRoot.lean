import OnlineReachabilityPreservers.StripeBudget
import OnlineReachabilityPreservers.WalkPowers

/-! Two tangent bounds for the seventh root. The first controls the
cost of clipping. The second controls the effect of deleting one row. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
open Real

def root (n : ℕ) := (n:ℝ)^((7:ℝ)⁻¹)

theorem power (n : ℕ) : root n ^ 7 = (n:ℝ) := by
  simpa [root] using rpow_inv_natCast_pow (Nat.cast_nonneg (α:=ℝ) n) (by decide : 7 ≠ 0)

theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    7*y^6*x ≤ x^7 + 6*y^7 := by
  rw [← sub_nonneg, show x^7+6*y^7-7*y^6*x =
    (x-y)^2*(x^5+2*x^4*y+3*x^3*y^2+4*x^2*y^3+5*x*y^4+6*y^5) by ring]
  positivity

theorem upper (n q : ℕ) :
    8*(n:ℝ)*root q ≤ (4*n+31*(q:ℝ))*root n := by
  have hn : 0 ≤ root n := by unfold root; positivity
  have hq : 0 ≤ root q := by unfold root; positivity
  have z := mul_le_mul_of_nonneg_right (tangent _ _ hq
    (show 0 ≤ 29/50*root n by positivity)) hn
  rw [power] at z
  have a : 0 ≤ (n:ℝ)*root n := by positivity
  have b : 0 ≤ (q:ℝ)*root n := by positivity
  have e := power n
  linarith only [z,a,b,congrArg (· * root q) e,congrArg (· * root n) e]

theorem near (n q : ℕ) :
    7*(n:ℝ)*root q ≤ (6*n+(q:ℝ))*root n := by
  have hn : 0 ≤ root n := by unfold root; positivity
  have hq : 0 ≤ root q := by unfold root; positivity
  have z := mul_le_mul_of_nonneg_right (tangent _ _ hq hn) hn
  rw [power,power] at z
  linarith only [z,congrArg (· * root q) (power n)]

end OnlineReachabilityPreservers.Twin
