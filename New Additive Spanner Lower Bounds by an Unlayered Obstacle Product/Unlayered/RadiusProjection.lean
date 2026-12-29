import Unlayered.RoundResults
import Unlayered.Accounting
namespace Unlayered.Annulus
open Outer
noncomputable section
variable {θ C t : ℝ} {p q : Point}

theorem sharp_cos (hc : 10000 ≤ C) (hθ : |θ| ≤ 1/C^5) (hs : 1/C^10 ≤ |θ|) :
    Real.cos θ ≤ 1 - 1/(4*C^20) := by
  have cp : 0 < C := by linarith
  have h : |θ| ≤ 1 := hθ.trans (by rw [div_le_iff₀ (by positivity),one_mul];exact one_le_pow₀ (by linarith))
  have hu := pow_le_pow_left₀ (abs_nonneg θ) h 2
  have h₁ : 3*|θ|/8 ≤ Real.sin (|θ|/2) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg θ),abs_nonneg θ]
  have h₂ := (pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq (Real.sin_sq_eq_half_sub _)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),Real.cos_abs] at h₂
  have h₃ := pow_le_pow_left₀ (by positivity) hs 2
  rw [div_pow,one_pow,← pow_mul,div_le_iff₀ (by positivity)] at h₃
  rw [show 10*2 = 20 by decide] at h₃
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ C^20 by positivity),
    show 0 ≤ |θ|^2*C^20 by positivity]

def realPoint (p : Point) : Accounting.Point := (p.1,p.2)

theorem span (p : Point) : Accounting.norm (realPoint p) = length p := rfl

theorem length_pos (ht : 1000 ≤ t) (hp : Suitable t p) : 0 < length p := by
  have tp : 0 < t := by linarith
  linarith only [half ht hp,show 0 < t^3 by positivity]

theorem project (ht : 1000 ≤ t) (hp : Suitable t p) (hq : Suitable t q) :
    Accounting.projection (realPoint p) (realPoint q) =
      length q * Real.cos (angle p-angle q) := by
  have he : Accounting.projection (realPoint p) (realPoint q) =
      (Outer.dot p q : ℝ) / length p := by
    rw [Accounting.projection,span,Outer.dot];simp only [realPoint];push_cast;ring
  rw [he,cosine hp hq,div_eq_iff (length_pos ht hp).ne']
  ring

/-- Proposition 8 in the paper's units and with the stated coefficient. -/
theorem proposition8 (hc : 10000 ≤ C) (ht : 1000 ≤ t)
    (hp : Suitable t p) (hq : Suitable t q)
    (hθ : |angle p-angle q| ≤ 1/C^5) (hs : 1/C^10 ≤ |angle p-angle q|) :
    Accounting.projection (realPoint p) (realPoint q) ≤ t^3*(1-1/(4*C^20)) := by
  have cp : 0 < C := by linarith
  have hn : 0 ≤ 1-1/(4*C^20) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ (by linarith : 1 ≤ C) (n := 20)]
  rw [project ht hp hq]
  exact (mul_le_mul_of_nonneg_left (sharp_cos hc hθ hs) (length_pos ht hq).le).trans
    (mul_le_mul_of_nonneg_right hq.outer hn)
end
end Unlayered.Annulus
