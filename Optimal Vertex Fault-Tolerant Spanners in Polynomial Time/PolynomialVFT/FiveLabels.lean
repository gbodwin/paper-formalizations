import PolynomialVFT.SwapGuarantee
namespace PolynomialVFT.Conditional

theorem mass25 : total (active 5 25) = 500 := by decide +kernel

theorem five_labels {n : ℕ} (hn : 5 ≤ n) : SwapGuarantee 5 n 3 := by
  have hv := Nat.le_pow_clog (by decide : 1 < 5) n
  by_cases hl : 5 ≤ Nat.clog 5 n
  · exact swaps_twelve le_rfl hn (Or.inl ⟨hl,hl.trans (Nat.le_self_pow (by decide) _)⟩)
  rcases hn.eq_or_lt with rfl|ht
  · exact swaps_twelve le_rfl le_rfl (Or.inr (Or.inr (Or.inl rfl)))
  have hd : 1 < Nat.clog 5 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using ht)
  by_cases he : Nat.clog 5 n = 2
  · rw [he] at hv
    have hm : total (active 5 n) ≤ 576 := by
      by_cases h : n = 25
      · subst n; rw [mass25]; decide
      · exact (active_spec _ _).2.1.trans (Nat.pow_le_pow_left (by omega : n ≤ 24) 2)
    apply swaps_test le_rfl hn (by decide) (by decide)
    rw [he]
    unfold passes
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hm) (by decide)
  apply swaps_twelve le_rfl hn
  right; right; right
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 2))
  rcases (by omega : Nat.clog 5 n = 3 ∨ Nat.clog 5 n = 4) with h|h <;> rw [h] <;> decide

end PolynomialVFT.Conditional
