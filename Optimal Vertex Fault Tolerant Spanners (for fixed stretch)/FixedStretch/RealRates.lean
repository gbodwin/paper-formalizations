import FixedStretch.Rates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FixedStretch
open Filter Asymptotics

/-- Actual real-power comparison function for the bit lower bounds. -/
noncomputable def growth (d k f n : ℕ) : ℝ :=
  (f : ℝ)^(((k-1 : ℕ) : ℝ) / (↑(k*d) : ℝ)) *
    (n : ℝ)^(((k+1 : ℕ) : ℝ) / (k : ℝ))

theorem growth_pow (d k f n : ℕ) (hd : d ≠ 0) (hk : k ≠ 0) :
    growth d k f n ^ (k*d) = ((f^(k-1)*n^((k+1)*d) : ℕ) : ℝ) := by
  have hkd : (↑(k*d) : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero hk hd
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold growth
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg f),
    div_mul_cancel₀ _ hkd, Real.rpow_natCast, pow_mul _ k d,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_mul_cancel₀ _ hk',
    Real.rpow_natCast, ← pow_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

theorem growth_pos (d k f n : ℕ) (hf : 0 < f) (hn : 0 < n) : 0 < growth d k f n :=
  mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hf) _)
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem power_iff (d k f : ℕ) (bits : ℕ → ℕ) (hd : d ≠ 0) (hk : k ≠ 0) (hf : 0 < f) :
    PowerLittleO d k f bits ↔ (fun n => (bits n : ℝ)) =o[atTop] growth d k f := by
  rw [isLittleO_iff]
  have ht := mul_ne_zero hk hd
  constructor
  · intro h c hc
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (pow_pos hc (k*d))
    obtain ⟨N,hN⟩ := h (m+1) (Nat.succ_pos _)
    apply eventually_atTop.mpr
    refine ⟨max N 1,?_⟩
    intro n hn
    have hp := growth_pos d k f n hf (le_trans (le_max_right N 1) hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hp.le]
    apply le_of_lt
    rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) (mul_pos hc hp).le ht, mul_pow]
    apply lt_trans _ (mul_lt_mul_of_pos_right hm (pow_pos hp _))
    rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity),growth_pow d k f n hd hk,mul_comm]
    exact_mod_cast hN n (le_trans (le_max_left N 1) hn)
  · intro h C hC
    have hpos : 0 < (2*(C : ℝ))⁻¹ := by positivity
    let c : ℝ := (2*(C : ℝ))⁻¹ ^ ((↑(k*d) : ℝ)⁻¹)
    have hc : 0 < c := Real.rpow_pos_of_pos hpos _
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h hc)
    refine ⟨max N 1,?_⟩
    intro n hn
    have hp := growth_pos d k f n hf (le_trans (le_max_right N 1) hn)
    have he := hN n (le_trans (le_max_left N 1) hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hp.le] at he
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) he (k*d)
    have hz : c^(k*d) = (2*(C : ℝ))⁻¹ := Real.rpow_inv_natCast_pow hpos.le ht
    rw [mul_pow,hz,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hs
    have hs' : (C : ℝ) * (bits n : ℝ)^(k*d) < growth d k f n^(k*d) := by
      nlinarith only [hs,pow_pos hp (k*d)]
    rw [growth_pow d k f n hd hk] at hs'
    exact_mod_cast hs'

theorem theorem4_real (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (girth : GirthFamily k) :
    ¬ ∃ bits, Fits .vertex (2*k-1) f bits ∧
      (fun n => (bits n : ℝ)) =o[atTop] growth 1 k f := by
  simpa only [power_iff 1 k f _ one_ne_zero (by omega) hf] using theorem4 k f hk hf girth

theorem theorem5_real (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (girth : GirthFamily k) :
    ¬ ∃ bits, Fits .edge (2*k-1) f bits ∧
      (fun n => (bits n : ℝ)) =o[atTop] growth (scale .edge k) k f := by
  have hd : scale .edge k ≠ 0 := by by_cases h : k = 2 <;> simp [scale,h]
  simpa only [power_iff _ k f _ hd (by omega) hf] using theorem5 k f hk hf girth

end FixedStretch
