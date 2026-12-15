import OnlineReachabilityPreservers.FacetsCube

/-! Five aspect inequalities for the same comparison, stated without fractional powers. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset
variable {a b H Y Z U V r : ℕ}

def Bound (H Y r U V : ℕ) : Prop := V*H^r ≤ U*Y^r

structure Bands (a b H Y : ℕ) : Prop where
  thin : b^5 ≤ a^4 → Bound H Y 15 (a^4) (b^5)
  quad : a^4 ≤ b^5 → Bound H Y 12 (b^5) (a^4)
  left : b^8 ≤ a^7 → Bound H Y 24 (a^7) (b^8)
  right : a^7 ≤ b^8 → Bound H Y 21 (b^8) (a^7)
  cube : Bound H Y 3 a b

theorem scaled {h l R : ℕ} (cap : H ≤ 11*Z ∨ H^3 ≤ 11^3*(a*b)^2)
    (aspect : V ≤ U) (size : R ≤ Z^r)
    (ident : V*(a*b)^(2*h) = U*R^l) (power : r*l = 3*h) :
    Bound H (11*Z) (3*h) U V := by
  unfold Bound
  rcases cap with low|high
  · exact Nat.mul_le_mul aspect (Nat.pow_le_pow_left low _)
  calc
    _ = V*(H^3)^h := by rw [pow_mul]
    _ ≤ V*(11^3*(a*b)^2)^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
    _ = 11^(3*h)*(V*(a*b)^(2*h)) := by rw [mul_pow (11^3),← pow_mul,← pow_mul,mul_left_comm]
    _ = 11^(3*h)*(U*R^l) := by rw [ident]
    _ ≤ 11^(3*h)*(U*(Z^r)^l) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))
    _ = _ := by rw [← pow_mul Z,power,mul_left_comm,mul_pow]

end OnlineReachabilityPreservers.Facets
