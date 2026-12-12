import OnlineReachabilityPreservers.GroveOrder

/-! A common order meeting the total deletion budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Finset Equiv
variable {V I : Type*} [Fintype V] [Fintype I] [LinearOrder V]

theorem average (D : I → Perm V → Finset V) (size : I → ℕ)
    (cost : ∀ i, 12*(∑ f, (D i f).card) ≤ 5*Fintype.card (Perm V)*size i) :
    ∃ f, 12*(∑ i, (D i f).card) ≤ 5*∑ i, size i := by
  classical
  by_contra! fail
  have upper := sum_le_sum (s := univ) fun i _ => cost i
  rw [← mul_sum,← mul_sum,sum_comm] at upper
  have lower := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Perm V)).Nonempty)
    (fun f _ => fail f)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,mul_left_comm,← mul_assoc] at lower
  exact lower.not_ge upper

end OnlineReachabilityPreservers.Detour.Grove
