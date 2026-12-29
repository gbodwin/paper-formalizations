import CoverEncodeSolveHost

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

/-- A common exponent bound leaves space for two encoded requests, two
guest regions, and the scratch buffers prepared between the two calls. -/
theorem successive_encoded_guest_buffers {dest len₁ len₂ gap w₁ w₂ b : ℕ}
    (hDest : dest ≤ 2^b) (hLen₁ : len₁ < 2^b) (hLen₂ : len₂ < 2^b)
    (hGap : gap ≤ 2^b) (hWidth₁ : w₁ ≤ b) (hWidth₂ : w₂ ≤ b) :
    dest+len₁+2^(w₁+1)+2 ≤ (2:ℕ)^(b+3) ∧
    dest+len₁+1+2^w₁+gap+len₂+2^(w₂+1)+2 ≤ (2:ℕ)^(b+3) := by
  have hPow₁ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hWidth₁
  have hPow₂ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hWidth₂
  have hB := Nat.two_pow_pos b
  rw [pow_add (2:ℕ) w₁ 1,pow_add (2:ℕ) w₂ 1,pow_add (2:ℕ) b 3]
  norm_num only [pow_one,Nat.reducePow]
  omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
