import OnlineReachabilityPreservers.FallingAccount

/-! Counts along arbitrary sequences. An empty eligible interval
counts vacuously in this general estimate. The two applications
below use nonempty bands at every counted index. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Falling
open Finset
variable {k a b c l R : ℕ} {Q r : ℕ → ℕ}

theorem weighted (lo : 6 ≤ k) (hi : k ≤ 8) (start : 2^c ≤ Q 0)
    (pos : ∀ j ≤ l, 0 < Q j) (ratio : ∀ j < l, Q j ≤ 2^r (j+1)*Q (j+1))
    (cap : Q l ≤ 2^b) (top : b ≤ 2*(a+l)) (bot : a+l ≤ 2*b+1) :
    48*c+47*l ≤ 256+32*(a+l+b)+debt k a Q r l := by
  have up := finish lo (pos _ le_rfl) cap top bot
  have h := (account lo hi start pos ratio a).trans (Nat.mul_le_mul_right _ up)
  rw [← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem count (lo : 6 ≤ k) (hi : k ≤ 8) (start : 2^c ≤ Q 0)
    (pos : ∀ j ≤ l, 0 < Q j) (ratio : ∀ j < l, Q j ≤ 2^R*Q (j+1))
    (cap : Q l ≤ 2^b) (top : b ≤ 2*(a+l)) (bot : a+l ≤ 2*b+1) :
    48*c+47*l ≤ 256+32*(a+l+b)+(47+48*R)*(wins k a Q l).card := by
  have h := weighted (r:=fun _ => R) lo hi start pos ratio cap top bot
  simpa only [debt,sum_const,smul_eq_mul,mul_comm _ (47+48*R)] using h

end OnlineReachabilityPreservers.Falling
