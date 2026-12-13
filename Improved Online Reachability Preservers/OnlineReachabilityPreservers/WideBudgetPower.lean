import OnlineReachabilityPreservers.LiftedBoxPower

/-! Numerical overlap of the lifted-box construction and the return counts.
All inequalities use integer powers, including at the endpoints. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
variable {n p M h : ℕ}

/-- In dimension four the lower construction meets the fourth-power
test at the path exponent 25/18. -/
theorem fourth (room : (10000*(h-1))^15*n^25 ≤ p^18) :
    LiftedPowerRange n p M ∨ 160000*(h-1)*n^3*p^2 ≤ M^4 := by
  by_cases large : 160000*(h-1)*n^3*p^2 ≤ M^4
  · exact .inr large
  left
  refine ⟨4,by decide,?_⟩
  change M^30 ≤ 2^30*n^10*p^24
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (M^30)^2 = (M^4)^15 := by ring
    _ ≤ (160000*(h-1)*n^3*p^2)^15 := Nat.pow_le_pow_left (le_of_not_ge large) _
    _ = (2^60*n^20*p^30)*((10000*(h-1))^15*n^25) := by ring
    _ ≤ (2^60*n^20*p^30)*p^18 := Nat.mul_le_mul_left _ room
    _ = (2^30*n^10*p^24)^2 := by ring

/-- In dimension three the corresponding overlap with the fifth-power
test occurs at path exponent 4/3. -/
theorem fifth (room : 15000000000^4*n^4 ≤ p^3) :
    LiftedPowerRange n p M ∨ 100*3*200^4*n^3*p^3 ≤ M^5 := by
  by_cases large : 100*3*200^4*n^3*p^3 ≤ M^5
  · exact .inr large
  left
  refine ⟨3,by decide,?_⟩
  change M^20 ≤ 2^20*n^8*p^15
  calc
    M^20 = (M^5)^4 := by ring
    _ ≤ (100*3*200^4*n^3*p^3)^4 := Nat.pow_le_pow_left (le_of_not_ge large) _
    _ = (2^20*n^8*p^12)*(15000000000^4*n^4) := by ring
    _ ≤ (2^20*n^8*p^12)*p^3 := Nat.mul_le_mul_left _ room
    _ = 2^20*n^8*p^15 := by ring

/-- The short-row case of the fifth-power test. If the cubic budget
test leaves too little room for the box, the fourth-power test works
already at mass p. -/
theorem short {B E : ℕ} (hp : 0 < p) (big : B^20 * E^3 * n ≤ p)
    (long : p ≤ M) (small : M ≤ B*p) :
    LiftedPowerRange n p M ∨ E*n^3*p^2 ≤ M^4 := by
  by_cases many : E*n^3 ≤ p^2
  · exact .inr <| calc
      _ ≤ p^2*p^2 := Nat.mul_le_mul_right _ many
      _ = p^4 := by ring
      _ ≤ M^4 := Nat.pow_le_pow_left long _
  have room : B^20*p^5 ≤ n^8 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      B^20*p^5*p = B^20*(p^2)^3 := by ring
      _ ≤ B^20*(E*n^3)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_ge many) _)
      _ = n^8*(B^20*E^3*n) := by ring
      _ ≤ n^8*p := Nat.mul_le_mul_left _ big
  left
  refine ⟨3,by decide,?_⟩
  change M^20 ≤ 2^20*n^8*p^15
  calc
    M^20 ≤ (B*p)^20 := Nat.pow_le_pow_left small _
    _ = 1*(B^20*p^5)*p^15 := by ring
    _ ≤ 2^20*n^8*p^15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) room)

end OnlineReachabilityPreservers.WideBudget
