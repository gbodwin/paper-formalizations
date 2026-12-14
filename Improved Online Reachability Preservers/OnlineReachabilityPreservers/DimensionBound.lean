import OnlineReachabilityPreservers.WindowScaleOutput
import OnlineReachabilityPreservers.LiftedBoxPower

/-! The box exponent is available uniformly, even when the dimension
is chosen after seeing the two budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Box
variable {n p k B h : ℕ}

theorem power (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p k B) (pos : 0 < h) :
    n^(2*h+2)*p^(h*(h+2)) ≤ (8*B)^((h+1)*(h+2)) := by
  let D := (h+1)*(h+2)
  have dense := full.dense hn hp
  have tiny : h^h ≤ 2^D := by
    have a : h ≤ 2^h := (Nat.lt_two_pow_self).le
    exact (Nat.pow_le_pow_left a h).trans (by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by unfold D; nlinarith))
  by_contra! bad
  have pay : h^h*(3*(8*B+1))^D ≤ 8^D*n^(2*h+2)*p^(h*(h+2)) := by
    calc
      _ ≤ 2^D*(3*(8*B+1))^D := Nat.mul_le_mul_right _ tiny
      _ ≤ 8^D*(8*B)^D := by
        rw [← mul_pow,← mul_pow]
        exact Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ bad.le
  obtain ⟨v,hv,q,hq,rows,_,simple,free,low,_⟩ :=
    exists_frozen_full_all_of_lifted_box_power hn hp (by omega) (by omega) pos pay
  have top := full.bound hv hq rows (fun i => (simple i).2) (fun j _ => free j)
  unfold mass at top
  omega

end OnlineReachabilityPreservers.Comparison.Box
