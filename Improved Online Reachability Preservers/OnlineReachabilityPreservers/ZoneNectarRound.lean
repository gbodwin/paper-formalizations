import OnlineReachabilityPreservers.PrismLiteral

/-! Select an integer dimension from the two budget scales. Both modulus costs must fit in the same dimension. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}


theorem round (pos : 0 < G) (small : G ≤ A) :
    ∃ h : ℕ, 0 < h ∧
      A*G^2*((h+1)^2+1) + A*(4*A^2+2*G^2) ≤ G*(h+1)*(4*A^2+2*G^2) ∧
      A*G^2*(h+3) ≤ G*(4*A^2+2*G^2) := by
  obtain ⟨j,upper,lower⟩ : ∃ j, 2*A ≤ G*j ∧ G*j ≤ 2*A+G := by
    refine ⟨2*A/G+1,?_,?_⟩
    · exact (Nat.lt_mul_div_succ (2*A) pos).le
    rw [mul_add,mul_one,mul_comm G]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have two : 2 ≤ j := by
    by_contra! bad
    have := Nat.mul_le_mul_left G (show j ≤ 1 by omega)
    omega
  refine ⟨j-1,by omega,?_⟩
  rw [show j-1+3 = j+2 by omega, Nat.sub_add_cancel (by omega)]
  constructor
  · obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le upper
    have le : e ≤ G := by omega
    have x := Nat.mul_le_mul_left A (Nat.pow_le_pow_left le 2)
    rw [show A*G^2*(j^2+1) = A*(G*j)^2+A*G^2 by ring,eq]
    nlinarith [Nat.zero_le (G^2*e)]
  have cap := Nat.mul_le_mul_left (A*G) lower
  nlinarith [Nat.zero_le (G^3),Nat.mul_le_mul_left G
    (show 2*A*G ≤ A^2+G^2 by nlinarith [sq_nonneg ((A : ℤ)-G)])]


end OnlineReachabilityPreservers.Nectar
