import OnlineReachabilityPreservers.HazelBound

/-! Opposite layers in the transposed table force a parallelogram. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] {a b c u v s : K}

def Equations (a b c u v s : K) :=
  a*u + b*v + c*s = 0 ∧ a*a*u + b*(2*a+b)*v + c*(2*a+2*b+c)*s = 0

theorem cross (h : Equations a b c u v s) :
    c*(b+c)*s = a*(a+b)*u := by
  linear_combination h.2 - (2*a+b)*h.1

theorem opposite (h : Equations a b c u v s) (ha : a ≠ 0) (hb : b ≠ 0)
    (alt : (a+b=0 ∧ b+c=0) ∨ a+c=0) : u-v+s = 0 := by
  rcases alt with ⟨h₁,h₂⟩|h₃
  · apply mul_left_cancel₀ ha
    linear_combination h.1 - (v-s)*h₁ - s*h₂
  have e : c = -a := by linear_combination h₃
  subst c
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  linear_combination (a+b)*h.1 - h.2

end OnlineReachabilityPreservers.Elm
