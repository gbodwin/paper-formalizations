import OnlineReachabilityPreservers.ZShiftCutoff

/-! Compare with all choices of the parameters of the earlier transfer,
including choices other than its named cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth

theorem strict_transfer {g h r k K : ℕ} (targets : 10 ≤ k ∧ k ≤ 16 ∨ k = 18)
    (prune : g*(g+1)+1 ≤ K) (volume : 2*h+6 ≤ K)
    (fit : k ≤ g+r+4) (budget : r+k ≤ h+6) : cutoff k < K := by
  have four : 4 ≤ g → 21 ≤ K := fun le =>
    (Nat.add_le_add_right (Nat.mul_le_mul le (Nat.add_le_add_right le 1)) 1).trans prune
  have five : 5 ≤ g → 31 ≤ K := fun le =>
    (Nat.add_le_add_right (Nat.mul_le_mul le (Nat.add_le_add_right le 1)) 1).trans prune
  have six : 6 ≤ g → 43 ≤ K := fun le =>
    (Nat.add_le_add_right (Nat.mul_le_mul le (Nat.add_le_add_right le 1)) 1).trans prune
  have seven : 7 ≤ g → 57 ≤ K := fun le =>
    (Nat.add_le_add_right (Nat.mul_le_mul le (Nat.add_le_add_right le 1)) 1).trans prune
  rcases targets with ⟨_,_⟩|rfl
  · interval_cases k <;> norm_num [cutoff,OrderedExpansion.depth] <;> omega
  norm_num [cutoff,OrderedExpansion.depth]
  omega

end OnlineReachabilityPreservers.ShiftWidth
