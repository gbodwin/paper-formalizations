import OnlineReachabilityPreservers.WeaveTrade

/-! A single indexed comparison at cutoff three with improved losses
in both the smaller and larger budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Weave
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M H : ℕ}

theorem powers (hn : 0 < n) (hp : 0 < p) (top : Ceiling n p M) (big : max n p ≤ M) :
    (n*p)^180 ≤ (max n p)^17*(512*M)^270 ∧ (n*p)^110 ≤ (min n p)^17*(512*M)^165 := by
  have enlarge : 64*M ≤ 512*M := Nat.mul_le_mul_right _ (by decide)
  have cube := (full_three_balanced_scale hn hp top).trans (Nat.pow_le_pow_left enlarge _)
  have quad := (full_three_quadratic_scale hn hp top).imp
    (fun le => le.trans (Nat.pow_le_pow_left enlarge _))
    (fun le => le.trans (Nat.pow_le_pow_left enlarge _))
  have box := (eighth hn hp top big).trans
    (Nat.pow_le_pow_left (show 256*M ≤ 512*M by omega) _)
  have both := trade (hn.trans_le (le_max_left n p)) (lt_min hn hp)
    (big.trans (by omega : M ≤ 512*M)) cube quad (hermitian hn hp top) box
  rwa [max_mul_min] at both

private theorem transfer {a : ℕ} (r : ℕ) (pos : 0 < a)
    (cap : H ≤ 5632*M ∨ H^3 ≤ 11^3*(n*p)^2)
    (bound : (n*p)^(2*r) ≤ a^17*(512*M)^(3*r)) :
    H^(3*r) ≤ a^17*(5632*M)^(3*r) := by
  rcases cap with low|high
  · exact (Nat.pow_le_pow_left low _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc
    _ = (H^3)^r := pow_mul ..
    _ ≤ (11^3*(n*p)^2)^r := Nat.pow_le_pow_left high _
    _ = 11^(3*r)*(n*p)^(2*r) := by rw [mul_pow,pow_mul,pow_mul (n*p)]
    _ ≤ 11^(3*r)*(a^17*(512*M)^(3*r)) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [mul_left_comm,← mul_pow,← mul_assoc]; rfl

set_option exponentiation.threshold 300 in
theorem indexed (hn : 0 < n) (hp : 0 < p) (top : Ceiling n p M) (big : max n p ≤ M)
    (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (hf : HalfBridgeFree (Before paths) 3) :
    let H := ∑ i, (paths i).length
    H^270 ≤ (max n p)^17*(5632*M)^270 ∧ H^165 ≤ (min n p)^17*(5632*M)^165 := by
  intro H
  have cap : H ≤ 5632*M ∨ H^3 ≤ 11^3*(n*p)^2 := by
    rcases half_three_mass_cubic_or_linear paths ss hf le_rfl with low|high
    · left
      unfold H
      omega
    exact .inr (high.trans (Nat.mul_le_mul_right _ (by decide)))
  have both := powers hn hp top big
  exact ⟨transfer 90 (hn.trans_le (le_max_left n p)) cap both.1,transfer 55 (lt_min hn hp) cap both.2⟩

end OnlineReachabilityPreservers.Weave
