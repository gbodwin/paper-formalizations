import OnlineReachabilityPreservers.PrimeMomentFullRows

/-! Quadratic equations over the fixed field of an automorphism of period dividing three. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] (f : K →+* K)

def Period : Prop := ∀ x, f (f (f x)) = x

def volume (x : K) : K := x * f x * f (f x)

theorem volume_fixed (cycle : Period f) (x : K) : f (volume f x) = volume f x := by
  simp only [volume,map_mul,cycle x]
  ring

theorem volume_unit {x : K} (hx : x ≠ 0) : volume f x ≠ 0 :=
  mul_ne_zero (mul_ne_zero hx ((map_ne_zero_iff f f.injective).mpr hx))
    ((map_ne_zero_iff f f.injective).mpr ((map_ne_zero_iff f f.injective).mpr hx))

theorem quadratic (cycle : Period f) {A B C x : K}
    (a : f A = A) (b : f B = B) (c : f C = C) (nz : B ≠ 0)
    (eq : A*x^2+B*x+C = 0) : f x = x := by
  have r := congrArg f eq
  simp only [map_add,map_mul,map_pow,map_zero,a,b,c] at r
  have product : (f x-x)*(A*(f x+x)+B) = 0 := by linear_combination r - eq
  rcases mul_eq_zero.mp product with h|h
  · exact sub_eq_zero.mp h
  have h' := congrArg f h
  simp only [map_add,map_mul,map_zero,a,b] at h'
  have product : A*(f (f x)-x) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.mp product with z|z
  · simp [z,nz] at h
  have e := congrArg f (sub_eq_zero.mp z)
  exact (e.symm.trans (cycle x))

theorem ratio (cycle : Period f) (odd : (2:K) ≠ 0)
    {a b c u v s : K} (ha : f a = a) (hb : f b = b) (hc : f c = c)
    (aa : a ≠ 0) (bb : b ≠ 0) (vv : v ≠ 0)
    (one : a*u+b*v+c*s = 0) (two : a*u^2+b*v^2+c*s^2 = 0) :
    f (u/v) = u/v := by
  apply quadratic f cycle (A := a*(a+c)) (B := 2*a*b) (C := b*(b+c))
  · simp [ha,hc]
  · rw [show (2:K) = 1+1 by ring,map_mul,map_mul,map_add,map_one,ha,hb]
  · simp [hb,hc]
  · exact mul_ne_zero (mul_ne_zero odd aa) bb
  field_simp
  linear_combination (a*u+b*v-c*s)*one+c*two

end OnlineReachabilityPreservers.Cedar
