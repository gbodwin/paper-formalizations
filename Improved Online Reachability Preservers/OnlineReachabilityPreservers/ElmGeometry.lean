import OnlineReachabilityPreservers.ElmProjection

/-! Any match on different consecutive slopes forces equal opposite sums in the plane. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Hazel
variable {K : Type*} [Field K] {r i j k l : K} {x y z w : K × K}

theorem alternating (ns : ¬ IsSquare r) (e : Match r x y z w i j k l)
    (a : j-i ≠ 0) (b : k-j ≠ 0) (c : l-k ≠ 0) (d : l-i ≠ 0)
    (xw : x ≠ w) (zw : z ≠ w) :
    y.1-x.1 + (w.1-z.1) = 0 ∧ y.2-x.2 + (w.2-z.2) = 0 := by
  have alt : (j-i+(k-j)=0 ∧ k-j+(l-k)=0) ∨ j-i+(l-k) = 0 := by
    rw [show j-i+(k-j)=k-i by abel,show k-j+(l-k)=l-j by abel]
    by_cases jl : l-j = 0
    · exact .inl ⟨(paired e a c xw zw).mpr jl,jl⟩
    have ki : k-i ≠ 0 := mt (paired e a c xw zw).mp jl
    right
    by_contra ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero a ki) ne) d)
      (positive ns xw) (displace jl e)
  obtain ⟨u,v⟩ := coordinates e
  constructor
  · linear_combination -opposite u a b alt
  linear_combination -opposite v a b alt

theorem two (ns : ¬ IsSquare r) (e : Match r x y z w i j j l)
    (a : j-i ≠ 0) (c : l-j ≠ 0) (d : l-i ≠ 0) (xw : x ≠ w) : False := by
  have h : j-i+(l-j) ≠ 0 := by rw [show j-i+(l-j) = l-i by abel];exact d
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero a a) h) d)
    (positive ns xw) (displace c e)

end OnlineReachabilityPreservers.Elm
