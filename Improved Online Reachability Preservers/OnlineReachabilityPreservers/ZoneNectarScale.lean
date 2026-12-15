import OnlineReachabilityPreservers.ZoneNectarCosts

/-! For any scale q and any bounds A and G on the larger budget and the excess above the square-root threshold, respectively, obtain a single simultaneous test. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}


private theorem interpolate {D E t u e : ℕ}
    (ha : 0 < a) (hq : 0 < q) (hd : 0 < D)
    (size : a ≤ q^A) (gap : q^G*a ≤ b^2) (mass : M^D ≤ q^E*a^D)
    (balance : t = j+u+e) (cost : E*t+A*e*D ≤ G*j*D) :
    M^t ≤ (b^2)^j*a^u := by
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < a^(e*D))
  calc
    _ = (M^D)^t*a^(e*D) := by rw [← pow_mul,← pow_mul,mul_comm t D]
    _ ≤ (q^E*a^D)^t*(q^A)^(e*D) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left mass _) (Nat.pow_le_pow_left size _)
    _ = q^(E*t+A*e*D)*a^(t*D) := by simp only [mul_pow,← pow_mul];ring
    _ ≤ q^(G*j*D)*a^(t*D) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq cost)
    _ = ((q^G*a)^j*a^u)^D*a^(e*D) := by rw [balance]; simp only [mul_pow,← pow_mul];ring
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left gap _)) _)

theorem scale (ha : 0 < a) (hq : 0 < q) (pos : 0 < G) (small : G ≤ A)
    (size : a ≤ q^A) (gap : q^G*a ≤ b^2)
    (mass : M^(4*A^2+2*G^2) ≤ q^(A*G^2)*a^(4*A^2+2*G^2)) : Prism.Test b a M := by
  obtain ⟨h,ph,first,second⟩ := round pos small
  have hd : 0 < 4*A^2+2*G^2 := by positivity
  apply costs ph
  · apply interpolate ha hq hd size gap mass (e := 1) (by ring)
    simpa using first
  simpa only [pow_one] using interpolate ha hq hd size gap mass (t := h+3)
    (j := 1) (u := h+2) (e := 0) (by ring) (by simpa using second)


end OnlineReachabilityPreservers.Nectar
