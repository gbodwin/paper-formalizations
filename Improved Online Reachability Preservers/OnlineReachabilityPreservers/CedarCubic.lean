import OnlineReachabilityPreservers.CedarOrbit

/-! The norm coordinate supplies a cubic along each line of fixed ratios. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] (f : K →+* K)

theorem parallel {u v : K} (vv : v ≠ 0) (h : f (u/v) = u/v) :
    f u = u*(f v/v) := by
  rw [map_div₀] at h
  rw [← mul_div_assoc]
  exact (eq_div_iff vv).mpr ((div_eq_div_iff ((map_ne_zero_iff f f.injective).mpr vv) vv).mp h)

theorem expansion (w r : K) :
    ∃ L Q : K, ∀ u, f u = u*r →
      volume f (w+u) = volume f w + L*u + Q*u^2 + (r*r*f r)*u^3 := by
  refine ⟨f w*f (f w) + w*r*f (f w) + w*f w*r*f r,
    r*f (f w)+ f w*r*f r + w*r*r*f r,?_⟩
  intro u eq
  simp only [volume,map_add,eq,map_mul]
  ring

set_option maxHeartbeats 800000 in
theorem independent (cycle : Period f) (odd : (2:K) ≠ 0)
    {a b c u v s w : K} (ha : f a = a) (hb : f b = b) (hc : f c = c)
    (aa : a ≠ 0) (uu : u ≠ 0) (uv : u ≠ v) (us : u ≠ s)
    (one : a*u+b*v+c*s = 0) (two : a*u^2+b*v^2+c*s^2 = 0)
    (third : a*(volume f (w+u)-volume f w)+b*(volume f (w+v)-volume f w)+
      c*(volume f (w+s)-volume f w) = 0) : False := by
  have prod : a*u*(u-s) = -(b*v*(v-s)) := by linear_combination two - s*one
  have nz := (mul_ne_zero (mul_ne_zero aa uu) (sub_ne_zero.mpr us))
  rw [prod,neg_ne_zero] at nz
  have nz' : b*v ≠ 0 := left_ne_zero_of_mul nz
  have bb := left_ne_zero_of_mul nz'
  have vv := right_ne_zero_of_mul nz'
  have cc : c ≠ 0 := by
    intro z
    apply mul_ne_zero (mul_ne_zero aa uu) (sub_ne_zero.mpr uv)
    linear_combination two - v*one - (s^2-v*s)*z
  let r := f v/v
  have left := parallel f vv (ratio f cycle odd ha hb hc aa bb vv one two)
  have mid : f v = v*r := by unfold r;field_simp
  have right := parallel f vv (ratio f cycle odd hc hb ha cc bb vv
    (show c*s+b*v+a*u = 0 by linear_combination one)
    (show c*s^2+b*v^2+a*u^2 = 0 by linear_combination two))
  obtain ⟨L,Q,F⟩ := expansion f w r
  rw [F u left,F v mid,F s right] at third
  have nr : r ≠ 0 := div_ne_zero ((map_ne_zero_iff f f.injective).mpr vv) vv
  have nc := mul_ne_zero (mul_ne_zero nr nr) ((map_ne_zero_iff f f.injective).mpr nr)
  have cube : a*u^3+b*v^3+c*s^3 = 0 := by
    apply (mul_eq_zero.mp (show (r*r*f r)*(a*u^3+b*v^3+c*s^3) = 0 by
      linear_combination third - L*one - Q*two)).resolve_left nc
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero aa uu) (sub_ne_zero.mpr uv)) (sub_ne_zero.mpr us)
  linear_combination cube - (v+s)*two + v*s*one

end OnlineReachabilityPreservers.Cedar
