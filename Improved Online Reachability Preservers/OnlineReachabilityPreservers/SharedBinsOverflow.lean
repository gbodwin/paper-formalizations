import OnlineReachabilityPreservers.SharedBinsMoment

/-! Bound the overflow even when the mean load equals the bin capacity.
Center each square at most s units below capacity. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {V I : Type*} {r s D : ℕ}

theorem bin (x a : ℕ) (margin : a + s*r ≤ r*D) :
    4*s*r^2*(x-D) + 2*r*a*x ≤ r^2*x^2 + a^2 := by
  by_cases low : x ≤ D
  · rw [Nat.sub_eq_zero_of_le low]
    nlinarith [sq_nonneg ((r:ℤ)*x-a)]
  have step := Nat.mul_le_mul_right (4*r*(x-D)) margin
  have eq : x-D+D = x := Nat.sub_add_cancel (le_of_not_ge low)
  generalize x-D = y at *
  rw [← eq]
  nlinarith only [step,sq_nonneg ((r:ℤ)*y+a-(r:ℤ)*D)]

theorem center (d : ℕ) (large : s^2+s ≤ D) (fit : d ≤ r*D) :
    ∃ a, a + s*r ≤ r*D ∧ d^2+a^2 ≤ 2*a*d + r*d := by
  by_cases near : d + s*r ≤ r*D
  · exact ⟨d,near,by nlinarith⟩
  let a := r*D-s*r
  have room := Nat.mul_le_mul_left r large
  have exactD : a + s*r = r*D := Nat.sub_add_cancel (by nlinarith)
  have big : r*s^2 ≤ d := by nlinarith
  have diff : d-a ≤ s*r := by omega
  have sq := Nat.pow_le_pow_left diff 2
  have lim : (s*r)^2 ≤ r*d := by nlinarith [Nat.mul_le_mul_left r big]
  have eq : d-a+a = d := Nat.sub_add_cancel (by omega)
  refine ⟨a,exactD.le,?_⟩
  rw [← eq]
  nlinarith only [sq,lim,congrArg (fun z => r*z) eq]

def waste (X : Finset V) (f : V → Fin r) (D : ℕ) :=
  ∑ b, (load X f b - D)

theorem estimate (X : Finset V) (f : V → Fin r) (pos : 0 < r)
    (large : s^2+s ≤ D) (fit : X.card ≤ r*D) :
    4*s*r*waste X f D + X.card^2 ≤ r*squares X f + r*X.card := by
  obtain ⟨a,room,bound⟩ := center X.card large fit
  have h := sum_le_sum (s := univ) fun b _ => bin (load X f b) a room
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,total,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  change 4*s*r^2*waste X f D + 2*r*a*X.card ≤ r^2*squares X f + r*a^2 at h
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [h,Nat.mul_le_mul_left r bound]

end OnlineReachabilityPreservers.SharedBins
