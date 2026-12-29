import Unlayered.AngularLoss
namespace Unlayered.Annulus
open Outer
noncomputable section
variable {p q : Point} {t C : ℝ}

theorem near_loss (hc : 10000 ≤ C) (ht : 1000 ≤ t) (hs : 16*C^5 ≤ t)
    (hp : Suitable t p) (hq : Suitable t q) (hθ : |angle p-angle q| ≤ 1/C^5) :
    16*C*((Outer.sq p : ℝ) - Outer.dot p q) ≤ Outer.sq p := by
  have cp : 0 < C := by linarith
  have tp : 0 < t := by linarith
  have h₁ := close_cos hc hθ
  have h₂ := tight hc hs
  have h₃ : C ≤ C^20 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ C) (by decide : 1 ≤ 20)
  have h₄ : 256*C*(1/t) ≤ t^3 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 1/t by positivity)]
  have h₅ : length p - length q ≤ 1/t := by linarith only [hp.outer,hq.inner]
  have h₆ : 16*C*(length p - length q*Real.cos (angle p-angle q)) ≤ length p := by
    linarith only [h₄,mul_le_mul_of_nonneg_left h₅ cp.le,half ht hp,hq.outer,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ length q from Real.sqrt_nonneg _),
      show 0 ≤ t^3 by positivity]
  rw [square,cosine hp hq]
  linarith only [mul_le_mul_of_nonneg_left h₆ (show 0 ≤ length p from Real.sqrt_nonneg _)]

theorem far_loss (hc : 10000 ≤ C) (ht : 1000 ≤ t) (hs : 16*C^5 ≤ t)
    (hp : Suitable t p) (hq : Suitable t q) (hθ : |angle p-angle q| ≤ 1/C^5)
    (hθ' : 1/C^10 ≤ |angle p-angle q|) :
    (Outer.sq p : ℝ) ≤ 32*C^20*((Outer.sq p : ℝ) - Outer.dot p q) := by
  have cp : 0 < C := by linarith
  have tp : 0 < t := by linarith
  have h₁ := far_cos hc hθ hθ'
  have h₂ := tight hc hs
  have h₅ : length q - length p ≤ 1/t := by linarith only [hq.outer,hp.inner]
  have h₆ : length p ≤ 32*C^20*(length p - length q*Real.cos (angle p-angle q)) := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₅ (show 0 ≤ C^20 by positivity),half ht hq,hp.outer,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ length q from Real.sqrt_nonneg _),
      show 0 ≤ t^3 by positivity]
  rw [square,cosine hp hq]
  linarith only [mul_le_mul_of_nonneg_left h₆ (show 0 ≤ length p from Real.sqrt_nonneg _)]

/-- Proposition 8 with an explicit coefficient. The scalar projection of q
on the direction p is written with the positive denominator cleared. -/
theorem stripe_loss {c β : ℕ} (h : Scale t c β) (hs : 16*(c : ℝ)^5 ≤ t)
    (U : Stripes t c β) (i j : Fin c × Fin β) (hne : i.1 ≠ j.1) :
    (Outer.sq (U.vec i) : ℤ) ≤ 32*(c : ℤ)^20*(Outer.sq (U.vec i)-Outer.dot (U.vec i) (U.vec j)) := by
  exact_mod_cast far_loss (by exact_mod_cast h.many : 10000 ≤ (c : ℝ)) h.large hs
    (U.fits i) (U.fits j) (U.narrow i j) (U.far i j hne)

end
end Unlayered.Annulus
