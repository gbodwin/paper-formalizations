import OnlineReachabilityPreservers.WeaveHermitian

/-! Integer certificates for the two possible budget exponents. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Weave

set_option exponentiation.threshold 300 in
theorem trade {a b z : ℕ} (a1 : 1 ≤ a) (b1 : 1 ≤ b) (large : a ≤ z)
    (cube : b^4 ≤ z^3) (quad : a^6 ≤ z^5 ∨ a^2*b^5 ≤ z^5)
    (herm : a^10 ≤ z^8 ∨ a^3*b^8 ≤ z^8) (box : a^40*b^9 ≤ z^45) :
    (a*b)^180 ≤ a^17*z^270 ∧ (a*b)^110 ≤ b^17*z^165 := by
  have z1 := a1.trans large
  suffices a^163*b^180 ≤ z^270 ∧ a^110*b^93 ≤ z^165 by
    constructor
    · rw [show (a*b)^180 = a^17*(a^163*b^180) by ring]
      exact Nat.mul_le_mul_left _ this.1
    rw [show (a*b)^110 = b^17*(a^110*b^93) by ring]
    exact Nat.mul_le_mul_left _ this.2
  rcases quad with balanced | thin
  · constructor
    · rcases herm with h | h
      · calc
          _ ≤ a^166*b^180 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right a1 (by decide))
          _ = ((a^10)^16*a^6)*(b^4)^45 := by ring
          _ ≤ ((z^8)^16*z^5)*(z^3)^45 := Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.pow_le_pow_left h _) balanced) (Nat.pow_le_pow_left cube _)
          _ = z^268 := by ring
          _ ≤ _ := Nat.pow_le_pow_right z1 (by decide)
      calc
        _ ≤ a^165*b^184 := Nat.mul_le_mul (Nat.pow_le_pow_right a1 (by decide))
          (Nat.pow_le_pow_right b1 (by decide))
        _ = (a^3*b^8)^23*(a^6)^16 := by ring
        _ ≤ (z^8)^23*(z^5)^16 := Nat.mul_le_mul (Nat.pow_le_pow_left h _)
          (Nat.pow_le_pow_left balanced _)
        _ = z^264 := by ring
        _ ≤ _ := Nat.pow_le_pow_right z1 (by decide)
    calc
      _ ≤ a^111*b^96 := Nat.mul_le_mul (Nat.pow_le_pow_right a1 (by decide))
        (Nat.pow_le_pow_right b1 (by decide))
      _ = ((a^6)^18*a^3)*(b^4)^24 := by ring
      _ ≤ ((z^5)^18*z^3)*(z^3)^24 := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left balanced _) (Nat.pow_le_pow_left large _))
        (Nat.pow_le_pow_left cube _)
      _ = _ := by ring
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (a^40*b^9)^5*(a^2*b^5)^63 := by ring
      _ ≤ (z^45)^5*(z^5)^63 := Nat.mul_le_mul (Nat.pow_le_pow_left box _)
        (Nat.pow_le_pow_left thin _)
      _ = _ := by ring
  calc
    _ = (a^40*b^9)^2*(a^2*b^5)^15 := by ring
    _ ≤ (z^45)^2*(z^5)^15 := Nat.mul_le_mul (Nat.pow_le_pow_left box _)
      (Nat.pow_le_pow_left thin _)
    _ = _ := by ring

end OnlineReachabilityPreservers.Weave
