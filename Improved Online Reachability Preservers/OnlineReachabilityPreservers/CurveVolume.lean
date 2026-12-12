import OnlineReachabilityPreservers.WengerPrimeVolume
import OnlineReachabilityPreservers.CurveAxis

/-! The volume calculation for the two asymmetric field constructions.
Both capacities may saturate at the Hermitian scale. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.Curve

open WengerPrime

/-- Evaluate the cubic bound at the mass of the unpadded witness. -/
theorem volume {n p A B S w d : ℕ} (positive : 0 < n*p) (product : A*B = S)
    (lo : n*p ≤ 4*S^3) (hi : 4*S^3 ≤ 39*(n*p))
    (nSquare : n^2 ≤ 8*p*A^3) (pSquare : p^2 ≤ 8*n*B^3)
    (widthFit : 256*n ≤ 257*(w*S) ∨ w = A)
    (degreeFit : 256*p ≤ 257*(d*S) ∨ d = 2*B) :
    (n*p)^2 ≤ 10*(w*d*S)^3 := by
  rcases widthFit with hw | hw <;> rcases degreeFit with hd | hd
  · exact unsaturated positive hi (by convert Nat.mul_le_mul hw hd using 1 <;> ring)
  · subst d
    apply saturation (s := n*(2*B))
    · calc
        _ = 2*n^2*p^2 := by ring
        _ ≤ 2*n^2*(8*n*B^3) := Nat.mul_le_mul_left _ pSquare
        _ = 2*(n*(2*B))^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    · convert Nat.mul_le_mul_right (2*B) hw using 1 <;> ring
  · subst w
    apply saturation (s := p*A)
    · calc
        _ = 2*p^2*n^2 := by ring
        _ ≤ 2*p^2*(8*p*A^3) := Nat.mul_le_mul_left _ nSquare
        _ = 16*(p*A)^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    · convert Nat.mul_le_mul_right A hd using 1 <;> ring
  · calc
      _ ≤ (4*S^3)^2 := Nat.pow_le_pow_left lo _
      _ = 2*(w*d*S)^3 := by rw [hw, hd, ← product]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end OnlineReachabilityPreservers.Curve
