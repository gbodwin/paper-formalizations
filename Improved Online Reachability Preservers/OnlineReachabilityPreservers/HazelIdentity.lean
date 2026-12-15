import OnlineReachabilityPreservers.HazelForm

/-! The scalar variance after the two vector displacements cancel. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hazel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] {a b c i j k l x y z w : K}

theorem centered (p : a*x + b*y + c*z = (a+b+c)*w)
    (s : a*(i+j)*x + b*(j+k)*y + c*(k+l)*z = (a+b+c)*(i+l)*w)
    (u : j = i+a) (v : k = j+b) (t : l = k+c) :
    a*(x-w)+b*(y-w)+c*(z-w) = 0 ∧
    a*a*(x-w)+b*(2*a+b)*(y-w)+c*(2*a+2*b+c)*(z-w) = 0 := by
  subst l k j
  constructor
  · linear_combination p
  linear_combination s - 2*i*p

theorem scalar (bc : b+c ≠ 0) (h : a*x+b*y+c*z = 0)
    (g : a*a*x+b*(2*a+b)*y+c*(2*a+2*b+c)*z = 0) :
    b*c*(b+c)*(a*x^2+b*y^2+c*z^2) = a*(a+b)*(a+c)*(a+b+c)*x^2 := by
  have left : b*(b+c)*y = -a*(a+2*b+c)*x := by
    linear_combination (2*a+2*b+c)*h - g
  have right : c*(b+c)*z = a*(a+b)*x := by linear_combination g - (2*a+b)*h
  apply mul_left_cancel₀ bc
  linear_combination c*(b*(b+c)*y-a*(a+2*b+c)*x)*left +
    b*(c*(b+c)*z+a*(a+b)*x)*right

theorem variance (bc : b+c ≠ 0)
    (p : a*x + b*y + c*z = (a+b+c)*w)
    (s : a*(i+j)*x + b*(j+k)*y + c*(k+l)*z = (a+b+c)*(i+l)*w)
    (u : j = i+a) (v : k = j+b) (t : l = k+c) :
    b*c*(b+c)*(a*x^2+b*y^2+c*z^2-(a+b+c)*w^2) =
      a*(a+b)*(a+c)*(a+b+c)*(x-w)^2 := by
  obtain ⟨h,g⟩ := centered p s u v t
  linear_combination scalar bc h g + 2*w*(b*c*(b+c))*h

end OnlineReachabilityPreservers.Hazel
