import OnlineReachabilityPreservers.ZoneGlintBetween

/-! The larger-budget power also tracks the variable exponent. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
variable {r : ℝ}

theorem maximum_power (hx : 0 ≤ x) (hy : 0 ≤ y) (u : Above x y z)
    (lo : 14017/20000 ≤ r) (hi : r ≤ 701/1000) :
    online r x y ≤ boundary r/4 * max x y + z := by
  rcases le_total y x with q|q
  · rw [max_eq_left q]
    have b := Elm.left hy q
    have low := max_le u.1 u.2.1
    unfold Elm.price at b
    have le : Cedar.upper x y ≤ x/12 + z := by linarith only [b,low]
    have diff := mul_le_mul_of_nonneg_right lo (show 0 ≤ 2*x-y by linarith)
    have d := mul_le_mul_of_nonneg_right hi hx
    unfold Cedar.upper at le
    unfold online boundary
    refine le_trans ?_ (le.trans (show x/12+z ≤ (9/5-2*r)/4*x+z by linarith only [hx,d]))
    exact max_le_max le_rfl (max_le_max le_rfl (by linarith only [diff]))
  rw [max_eq_right q]
  rcases le_total (4*x) (3*y) with s|s
  · refine (wide hx s u hi).trans (add_le_add_left ?_ _)
    linarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ boundary r by unfold boundary;linarith)]
  have e := path_bound hx q u
  unfold Cedar.upper at e
  have d := mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr s)
  have t := mul_le_mul_of_nonneg_right hi hy
  have g : 3/4*x + 1/2*y ≤ (2-2*r)*x + r*y := by
    linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*x-y by linarith),q,hy]
  unfold online boundary
  apply max_le
  · rw [max_eq_right q]
    linarith only [(basic u).2.1,t,hy]
  apply (max_le g le_rfl).trans
  linarith only [(max_le_iff.mp (max_le_iff.mp e).2).2,d]

end
end OnlineReachabilityPreservers.FourFrontier
