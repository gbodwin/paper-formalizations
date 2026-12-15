import OnlineReachabilityPreservers.ZoneNectarMaximum

/-! Turn the improved scale into a bound for every indexed half system at cutoff three. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}


theorem factor {E : ℕ} (hq : 0 < q) (gap : q^G*a ≤ b^2) (cap : 3*E ≤ G*r) :
    q^(3*E)*a^r ≤ (b^2)^r := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq cap)).trans ?_
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left gap _

theorem ratio {E : ℕ} (le : q^(3*E)*a^r ≤ (b^2)^r)
    (lower : q^E*a^r ≤ (9*M)^r)
    (upper : H ≤ 99*M ∨ H^3 ≤ 11^3*(a*b)^2) :
    q^(3*E)*a^r*H^(3*r) ≤ (b^2)^r*(99*M)^(3*r) := by
  rcases upper with low|high
  · exact Nat.mul_le_mul le (Nat.pow_le_pow_left low _)
  calc
    _ = q^(3*E)*a^r*(H^3)^r := by rw [pow_mul H]
    _ ≤ q^(3*E)*a^r*(11^3*(a*b)^2)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
    _ = (b^2)^r*11^(3*r)*(q^E*a^r)^3 := by simp only [mul_pow,← pow_mul];ring
    _ ≤ (b^2)^r*11^(3*r)*((9*M)^r)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)
    _ = _ := by rw [← pow_mul (9*M),mul_comm r 3,mul_assoc,← mul_pow,← mul_assoc 11];rfl

theorem feasibleFactor : 3*(A*G^2) ≤ G*(4*A^2+2*G^2) := by
  have : 2*A*G ≤ A^2+G^2 := by nlinarith [sq_nonneg ((A : ℤ)-G)]
  nlinarith [Nat.mul_le_mul_left G this, Nat.zero_le (A^2*G), Nat.zero_le (A*G^2)]

theorem indexed (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M) (big : max n p ≤ M)
    (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (hf : HalfBridgeFree (Before paths) 3)
    (hq : 0 < q) (pos : 0 < G) (small : G ≤ A)
    (size : max n p ≤ q^A) (gap : q^G*max n p ≤ (min n p)^2) :
    let H := ∑ i, (paths i).length
    let D := 4*A^2+2*G^2
    q^(3*(A*G^2))*(max n p)^D*H^(3*D) ≤ ((min n p)^2)^D*(99*M)^(3*D) := by
  intro H D
  apply ratio (factor hq gap feasibleFactor) (maximum hn hp top big hq pos small size gap)
  rw [max_mul_min]
  rcases half_three_mass_cubic_or_linear paths ss hf le_rfl with low|high
  · left
    unfold H
    omega
  exact .inr (high.trans (Nat.mul_le_mul_right _ (by decide)))

end OnlineReachabilityPreservers.Nectar
