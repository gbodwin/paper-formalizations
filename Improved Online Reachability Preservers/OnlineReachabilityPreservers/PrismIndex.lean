import OnlineReachabilityPreservers.PrismTrade

/-! A single indexed comparison at cutoff three with improved losses
in both the smaller and larger budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Prism
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M H : ℕ}

theorem powers (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M) (big : max n p ≤ M) :
    (n*p)^32 ≤ (max n p)^3*(512*M)^48 ∧ (n*p)^98 ≤ (min n p)^15*(512*M)^147 := by
  have enlarge : 64*M ≤ 512*M := Nat.mul_le_mul_right _ (by decide)
  have cube := (full_three_balanced_scale hn hp top).trans (Nat.pow_le_pow_left enlarge _)
  have quad := (full_three_quadratic_scale hn hp top).imp
    (fun le => le.trans (Nat.pow_le_pow_left enlarge _))
    (fun le => le.trans (Nat.pow_le_pow_left enlarge _))
  have box := lower hn hp top big
  have both := trade (hn.trans_le (le_max_left n p)) (lt_min hn hp)
    (big.trans (by omega : M ≤ 512*M)) cube quad (Weave.hermitian hn hp top) box
  rwa [max_mul_min] at both

private theorem transfer {a : ℕ} (r : ℕ) (pos : 0 < a)
    (cap : H ≤ 5632*M ∨ H^3 ≤ 11^3*(n*p)^2)
    (bound : (n*p)^(2*r) ≤ a*(512*M)^(3*r)) :
    H^(3*r) ≤ a*(5632*M)^(3*r) := by
  rcases cap with low|high
  · exact (Nat.pow_le_pow_left low _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc
    _ = (H^3)^r := pow_mul ..
    _ ≤ (11^3*(n*p)^2)^r := Nat.pow_le_pow_left high _
    _ = 11^(3*r)*(n*p)^(2*r) := by rw [mul_pow,pow_mul,pow_mul (n*p)]
    _ ≤ 11^(3*r)*(a*(512*M)^(3*r)) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [mul_left_comm,← mul_pow,← mul_assoc]; rfl

theorem indexed (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M) (big : max n p ≤ M)
    (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (hf : HalfBridgeFree (Before paths) 3) :
    let H := ∑ i, (paths i).length
    H^16 ≤ max n p*(5632*M)^16 ∧ H^49 ≤ (min n p)^5*(5632*M)^49 := by
  intro H
  have cap : H ≤ 5632*M ∨ H^3 ≤ 11^3*(n*p)^2 := by
    rcases half_three_mass_cubic_or_linear paths ss hf le_rfl with low|high
    · left
      unfold H
      omega
    exact .inr (high.trans (Nat.mul_le_mul_right _ (by decide)))
  have both := powers hn hp top big
  have first := transfer 16 (pow_pos (hn.trans_le (le_max_left n p)) 3) cap both.1
  have second := transfer 49 (pow_pos (lt_min hn hp) 15) cap both.2
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow,← pow_mul,← pow_mul]
    exact first
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  exact second

end OnlineReachabilityPreservers.Prism
