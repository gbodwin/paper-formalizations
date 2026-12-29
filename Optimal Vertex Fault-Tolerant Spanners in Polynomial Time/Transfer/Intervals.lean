import PolynomialVFT.ShortIntervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PolynomialVFT.Range52

/-- The real backward interval in Baker–Harman–Pintz, Theorem 1.
This is a proposition supplied as an explicit external premise. -/
def Backward : Prop := ∃ X : ℝ, ∀ x : ℝ, X < x →
  ∃ p : ℕ, Nat.Prime p ∧ x - x^((21:ℝ)/40) ≤ p ∧ (p:ℝ) ≤ x

theorem even_endpoint (h : Backward) : BHP := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt X
  refine ⟨max N 2,?_⟩
  intro q hq
  have ht : N ≤ 2*q := by omega
  have he : X < ((2*q:ℕ):ℝ) := hN.trans_le (by exact_mod_cast ht)
  obtain ⟨p,hp,hl,hu⟩ := hX _ he
  have hi : p ≤ 2*q := by exact_mod_cast hu
  have hn : p < 2*q := by
    by_contra! hc
    have eq := Nat.le_antisymm hi hc
    have hh := hp.eq_one_or_self_of_dvd 2 (by rw [eq]; exact dvd_mul_right 2 q)
    omega
  refine ⟨p,hp,hn,?_⟩
  have hb : ((2*q-p:ℕ):ℝ) ≤ ((2*q:ℕ):ℝ)^((21:ℝ)/40) := by
    rw [Nat.cast_sub hi]
    linarith
  have hh := pow_le_pow_left₀ (by positivity) hb 40
  have eq (x : ℝ) (hx : 0 ≤ x) : (x^((21:ℝ)/40))^(40:ℕ) = x^(21:ℕ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  rw [eq _ (by positivity)] at hh
  exact_mod_cast hh

end PolynomialVFT.Range52
