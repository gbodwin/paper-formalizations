import Hierarchy.Fidelity

/-! The pinned statements with unshifted paper indices. A single pair of
bounds covers both spanners and oracles. -/
set_option autoImplicit false
namespace Hierarchy
open Filter
open scoped Classical

theorem weakening {K : ℕ} (hK : 2 ≤ K) : exponent (K+1) < exponent K := by
  have ht : 1 < (2:ℝ)^K := one_lt_pow₀ (by norm_num) (by omega)
  unfold exponent
  rw [pow_succ]
  exact add_lt_add_right (one_div_lt_one_div_of_lt (by linarith) (by linarith)) _

theorem theorem_2_8_11 {K : ℕ} (hK : 2 ≤ K) {α c : ℝ}
    (hα : α < exponent K) (hc : c < 2 / ((K:ℝ)-1)^power K) (A p : ℝ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ d : ℕ, D ≤ d → f d ≤ d + c * (d : ℝ)^power K + A * (Real.log (n : ℝ))^p) →
      PaperBound n f α := by
  cases K with
  | zero => omega
  | succ k =>
    rw [Nat.cast_succ, add_sub_cancel_right] at hc
    filter_upwards [sublinear (k := k) (by omega) hα hc A p D] with n hn
    exact fun f hf => (hn f hf).paper

theorem theorem_2_10_11 {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : α < exponent K) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ ε β : ℝ, 0 < ε →
      ε*((K : ℝ)-1)^2 ≤ 1/4 → 1/ε + 2 ≤ (n : ℝ)^η →
      β < (1/(ε*((K : ℝ)-1)))^(K-1) / 4 →
      ∀ f : ℕ → ℝ, (∀ d : ℕ, f d ≤ (1+ε)*d + β) → PaperBound n f α := by
  cases K with
  | zero => omega
  | succ k =>
    obtain ⟨η,hη,h⟩ := mixed (k := k) (by omega) hα
    refine ⟨η,hη,?_⟩
    filter_upwards [h] with n hn
    simp only [Nat.cast_succ, add_sub_cancel_right, Nat.add_sub_cancel]
    exact fun ε β he hs hu hb f hf => (hn ε β he hs hu hb f hf).paper

end Hierarchy
