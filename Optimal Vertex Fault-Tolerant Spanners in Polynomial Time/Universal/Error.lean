import Mathlib.NumberTheory.Chebyshev

noncomputable section
namespace PolynomialVFT.Universal
open Filter Real Asymptotics Chebyshev
open scoped Chebyshev

/-- A quantitative PNT with some positive exponential constant. -/
def Estimate := ∃ c : ℝ, 0 < c ∧
    (ψ - id) =O[atTop] fun x : ℝ => x * exp (-c * log x ^ ((1:ℝ)/10))

theorem exp_lower {c C L : ℝ} (hc : 0 < c) (hl : 0 ≤ L)
    (hh : 1000*C*(Nat.factorial 20 : ℝ)/c^20 ≤ L) :
    1000*C*L ≤ exp (c * L ^ ((1:ℝ)/10)) := by
  refine le_trans ?_ (pow_div_factorial_le_exp _ (by positivity) 20)
  rw [le_div_iff₀ (by positivity),mul_pow,← rpow_mul_natCast hl,
    show (1:ℝ)/10 * ↑(20:ℕ) = ↑(2:ℕ) by norm_num,rpow_natCast]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hh) hl]

theorem scaled {x c C : ℝ} (hx : 0 < x) (hl : 0 < log x)
    (h : ‖ψ x - x‖ ≤ C * ‖x * exp (-c * log x ^ ((1:ℝ)/10))‖)
    (he : 1000*C*log x ≤ exp (c * log x ^ ((1:ℝ)/10))) :
    |ψ x - x| * (1000*log x) ≤ x := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (mul_pos hx (exp_pos _)),neg_mul,exp_neg] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1000*log x)).trans ?_
  rw [← div_eq_mul_inv,← mul_div_assoc,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [mul_le_mul_of_nonneg_left he hx.le])

theorem powers_error {x : ℝ} (hx : 1 ≤ x) (hl : 96000 ≤ log x) :
    (ψ x - θ x) * (1000*log x) ≤ x := by
  have hx' : 0 < x := by linarith
  have hl' : 0 < log x := by linarith
  have he := pow_div_factorial_le_exp (log x/2) (by positivity) 3
  have hf : exp (log x/2) = √x := by
    rw [sqrt_eq_rpow,Real.rpow_def_of_pos hx']; ring_nf
  rw [hf] at he
  norm_num [Nat.factorial] at he
  have hb : 2000 * log x ^ 2 ≤ √x := by
    linarith only [he,mul_le_mul_of_nonneg_right hl (sq_nonneg (log x))]
  refine (mul_le_mul_of_nonneg_right (psi_sub_theta_le hx) (by positivity : 0 ≤ 1000*log x)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hb (sqrt_nonneg x),sq_sqrt hx'.le]

theorem eventually_scaled (h : Estimate) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 ≤ x ∧ 96000 ≤ log x ∧
      |ψ x - x| * (1000*log x) ≤ x := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨C,_,hb⟩ := h.exists_pos
  apply eventually_atTop.mp
  filter_upwards [hb.bound,eventually_ge_atTop 1,tendsto_log_atTop.eventually
      (eventually_ge_atTop 96000),tendsto_log_atTop.eventually
      (eventually_ge_atTop (1000*C*(Nat.factorial 20 : ℝ)/c^20))] with x hx h1 h2 h3
  exact ⟨h1,h2,scaled (by linarith) (by linarith) hx (exp_lower hc (by linarith) h3)⟩

end PolynomialVFT.Universal
