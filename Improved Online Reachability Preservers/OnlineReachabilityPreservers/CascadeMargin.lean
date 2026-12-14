import OnlineReachabilityPreservers.CascadeQuota

/-! A factor-six interval. Here a counts selected rows, b counts those
above the common cap D, W pays one original width for each row,
S is the selected mass and F its sum after clipping at D. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade

private theorem small {a b M S W C : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ M) (hw : 0 ≤ W)
    (lo : 83*M + 180*W ≤ 180*S) (room : 31*M ≤ 16*(C+W)) (few : 4*b ≤ a) :
    4*M*a*(a+5*b)+9*a*b*S ≤ 9*(a*a*S+b*(a+5*b)*C) := by
  have one := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg ha (sub_nonneg.mpr (show b ≤ a by omega)))
  have two := mul_nonneg (sub_nonneg.mpr room) (mul_nonneg hb (show 0 ≤ a+5*b by omega))
  have three := mul_nonneg (sq_nonneg (24*a-537*b)) hm
  have four := mul_nonneg (mul_nonneg (sub_nonneg.mpr few) (show 0 ≤ a+2*b by omega)) hw
  nlinarith only [one,two,three,four,mul_nonneg (sq_nonneg b) hw,mul_nonneg (sq_nonneg b) hm]

private theorem large {a b M S W C : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ M) (hw : 0 ≤ W)
    (lo : 83*M + 180*W ≤ 180*S) (room : 31*M ≤ 16*(C+W)) (up : S ≤ M)
    (many : a ≤ 4*b) (sub : b ≤ a) :
    4*M*a*(a+5*b)+9*a*b*S ≤ 9*(a*a*S+b*(a+5*b)*C) := by
  have one := mul_nonneg (show 0 ≤ 180*S-83*M by omega) (mul_nonneg ha (sub_nonneg.mpr sub))
  have two := mul_nonneg (show 0 ≤ 720*C-1007*M by omega) (mul_nonneg hb (show 0 ≤ a+5*b by omega))
  have three := mul_nonneg (mul_nonneg (sub_nonneg.mpr many) hb) hm
  nlinarith only [one,two,three,mul_nonneg (sq_nonneg a) hm,mul_nonneg (sq_nonneg b) hm]

theorem margin {a b M S W D x F : ℕ} (pos : 0 < a) (sub : b ≤ a)
    (lo : 83*M + 180*W ≤ 180*S) (up : S ≤ M) (room : 31*M ≤ 16*(a*D+W))
    (top : S + b*D ≤ F + 6*b*x)
    (floor : a*x+b*D ≤ F+b*x) : 4*M ≤ 9*F := by
  have lhs : 4*M*a*(a+5*b)+9*a*b*S ≤ 9*(a*a*S+b*(a+5*b)*(a*D)) := by
    zify at *
    rcases le_total (4*(b:ℤ)) (a:ℤ) with few|many
    · exact small (by omega) (by omega) (by omega) (by omega) lo room few
    exact large (by omega) (by omega) (by omega) (by omega) lo room up many sub
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a*(a+5*b) by positivity)
  zify at *
  have e := mul_le_mul_of_nonneg_right top (show 0 ≤ (a:ℤ)*(a-b) by
    exact mul_nonneg (by omega) (by omega))
  have f := mul_le_mul_of_nonneg_right floor (show 0 ≤ 6*(a:ℤ)*b by positivity)
  nlinarith only [lhs,e,f]

end OnlineReachabilityPreservers.Cascade
