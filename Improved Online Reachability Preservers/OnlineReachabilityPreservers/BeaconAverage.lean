import OnlineReachabilityPreservers.BeaconMask

/-! Average the injection bound using one active color. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beacon
open Finset Ledger
variable {I R T : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype T]

theorem mask_count (A B : T → Finset I) (key : T → R) (b : ℕ) [NeZero b]
    (small : ∀ t, (A t).card ≤ 4) (few : ∀ t, 2*(B t).card ≤ b) (off : ∀ t, Disjoint (A t) (B t))
    (unique : ∀ f t u, See f (A t) (B t) → See f (A u) (B u) → key t = key u → t = u) :
    Fintype.card T ≤ 2*b^4 * Fintype.card R := by
  classical
  let seen (f : I → Fin b) := univ.filter fun t => See (active f) (A t) (B t)
  have bound (f) : (seen f).card ≤ Fintype.card R := by
    have inj : Set.InjOn key (seen f) := fun t ht u hu =>
      unique (active f) t u (mem_filter.mp ht).2 (mem_filter.mp hu).2
    rw [← card_image_of_injOn inj]
    exact card_le_univ _
  let N := Fintype.card (I → Fin b)
  have cost (t) := pay (b := b) (A t) (B t) (small t) (few t) (off t)
  apply Nat.le_of_mul_le_mul_right _ (show 0<N from Fintype.card_pos)
  have sum := sum_le_sum (s := univ) fun t _ => cost t
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,sum_comm] at sum
  apply sum.trans
  rw [mul_assoc (2*b^4) (Fintype.card R) N]
  apply Nat.mul_le_mul_left
  simp only [← card_filter]
  simpa [N,mul_comm] using sum_le_sum (s := univ) fun f _ => bound f

end OnlineReachabilityPreservers.Detour.Beacon
