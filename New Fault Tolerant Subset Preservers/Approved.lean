import Local18

/-! ICALP §3.1, lines 797–815. Keep the logarithm of the printed
estimate separate from the stronger bound in Compare26.growing. -/
namespace SubsetFT.Compare26

/-- An arbitrary logarithm factor L and a constant C in the original
estimate. Taking fourth powers avoids any rounding of fractional powers. -/
theorem printedThreshold {m n s C L k : Nat} (pn : 0 < n)
    (estimate : m^4 ≤ C^4 * n^6 * s^3 * L^4)
    (large : (k*C)^4 * L^4 < s) :
    (k*m)^4 < n^6 * s^4 := by
  have ps := Nat.lt_of_le_of_lt (Nat.zero_le _) large
  have lt := Nat.mul_lt_mul_of_pos_left large
    (Nat.mul_pos (Nat.pow_pos (n:=6) pn) (Nat.pow_pos (n:=3) ps))
  rw [Nat.mul_pow] at lt
  rw [Nat.mul_pow,Nat.pow_succ s 3]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ estimate)
    (lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq lt (by ac_rfl)))

/-- For every constant B, eventually |S| exceeds B times log^4 n.
The conclusion is the little-o test at every positive reciprocal accuracy.
The premise is only for the comparison, never for Theorem 26 itself. -/
theorem printedComparison {m s : Nat → Nat} {C n₀ : Nat}
    (estimate : ∀ n, n₀ ≤ n → (m n)^4 ≤ C^4 * n^6 * (s n)^3 * n.log2^4)
    (dominates : ∀ B : Nat, ∃ N, ∀ n, N ≤ n → B*n.log2^4 < s n) :
    ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → (k*m n)^4 < n^6 * (s n)^4 := by
  intro k _
  obtain ⟨N,h⟩ := dominates ((k*C)^4)
  exact ⟨N+n₀+1,fun n hn => printedThreshold (by omega)
    (estimate n (by omega)) (h n (by omega))⟩

end SubsetFT.Compare26
