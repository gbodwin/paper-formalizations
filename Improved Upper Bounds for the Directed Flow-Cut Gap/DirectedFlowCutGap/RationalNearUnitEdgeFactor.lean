import DirectedFlowCutGap.ExactNearUnitEdgeFactor

/-! The rational guard for the exact edge factor in the small positive
surplus interval. -/
namespace DirectedFlowCutGap.RationalNearUnitEdgeFactor

open scoped NNReal NNRat
open ExactFlowCutGap (efg efg_eq_two_of_small_surplus)

/-- The rational test uses addition and multiplication on nonnegative
numbers. The corresponding real interval uses the surplus above one. -/
abbrev SmallSurplus (n : ℕ) (W : ℚ≥0) : Prop :=
  4 ≤ n ∧ 1 < W ∧ ((n - 1 : ℕ) : ℚ≥0) * W ≤ ((n - 1 : ℕ) : ℚ≥0) + 1 / 2

theorem exact_of_smallSurplus {n : ℕ} {W : ℚ≥0} (guard : SmallSurplus n W) :
    efg n (W : ℝ≥0) = 2 := by
  obtain ⟨vertices,above,fits⟩ := guard
  have realAbove : (1 : ℝ≥0) < (W : ℝ≥0) := by exact_mod_cast above
  apply efg_eq_two_of_small_surplus vertices realAbove
  let x : ℝ≥0 := ((n - 1 : ℕ) : ℝ≥0)
  have budget : x * (W : ℝ≥0) ≤ x + 1 / 2 := by
    simpa only [x,NNRat.cast_mul,NNRat.cast_add,NNRat.cast_div,NNRat.cast_natCast,
      NNRat.cast_one,NNRat.cast_ofNat] using (NNRat.cast_le (K := ℝ≥0)).mpr fits
  have surplus : x * ((W : ℝ≥0) - 1) + x = x * (W : ℝ≥0) := by
    calc
      _ = x * (((W : ℝ≥0) - 1) + 1) := by rw [mul_add,mul_one]
      _ = _ := by rw [tsub_add_cancel_of_le realAbove.le]
  exact (add_le_add_iff_right x).mp (surplus.trans_le (budget.trans_eq (add_comm x _)))

end DirectedFlowCutGap.RationalNearUnitEdgeFactor
