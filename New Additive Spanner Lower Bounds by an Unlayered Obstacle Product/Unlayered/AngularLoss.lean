import Unlayered.Ribbons
namespace Unlayered.Annulus
open Outer Real
noncomputable section
variable {p q : Point} {t θ C : ℝ}

theorem Suitable.trig (hp : Suitable t p) :
    length p * Real.cos (angle p) = p.1 ∧ length p * Real.sin (angle p) = p.2 := by
  have hx : 0 < (p.1 : ℝ) := by exact_mod_cast hp.bend.1
  let d := √(1+slope p^2)
  have hd : 0 < d := by unfold d;positivity
  have he : length p = (p.1 : ℝ)*d := by
    have he' : length p ^ 2 = ((p.1 : ℝ)*d)^2 := by
      rw [sq_length,mul_pow,show d^2 = 1+slope p^2 from Real.sq_sqrt (by positivity),
        mul_add,mul_one,← mul_pow,hp.slope_eq]
    exact le_antisymm (le_of_sq_le_sq he'.le (by positivity))
      (le_of_sq_le_sq he'.ge (Real.sqrt_nonneg _))
  rw [he,angle,Real.cos_arctan,Real.sin_arctan]
  change (p.1 : ℝ)*d*(1/d) = _ ∧ (p.1 : ℝ)*d*(slope p/d) = _
  constructor
  · field_simp
  · rw [mul_assoc,mul_div_cancel₀ _ hd.ne',hp.slope_eq]

theorem cosine (hp : Suitable t p) (hq : Suitable t q) :
    (Outer.dot p q : ℝ) = length p * length q * Real.cos (angle p-angle q) := by
  rw [Real.cos_sub,Outer.dot]
  push_cast
  have he : length p * length q *
      (Real.cos (angle p) * Real.cos (angle q) + Real.sin (angle p) * Real.sin (angle q)) =
      length p * Real.cos (angle p) * (length q * Real.cos (angle q)) +
      length p * Real.sin (angle p) * (length q * Real.sin (angle q)) := by ring
  rw [he,hp.trig.1,hq.trig.1,hp.trig.2,hq.trig.2]

theorem tight (hc : 10000 ≤ C) (ht : 16*C^5 ≤ t) :
    256*C^20*(1/t) ≤ t^3 := by
  have cp : 0 < C := by linarith
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [← mul_div_assoc,div_le_iff₀ tp]
  linarith only [pow_le_pow_left₀ (by positivity) ht 4,show 0 ≤ C^20 by positivity]

theorem half (ht : 1000 ≤ t) (hp : Suitable t p) : t^3 ≤ 2*length p := by
  have ht' : 0 < t := by linarith
  have hn : 1/t ≤ 1 := by rw [div_le_iff₀ ht'];linarith
  linarith only [hp.inner,hn,pow_le_pow_left₀ (by norm_num) ht 3]

theorem close_cos (hc : 10000 ≤ C) (hθ : |θ| ≤ 1/C^5) :
    64*C*(1-Real.cos θ) ≤ 1 := by
  have cp : 0 < C := by linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hθ 2
  rw [sq_abs,div_pow,one_pow,← pow_mul,le_div_iff₀ (by positivity)] at hs
  have h' : 32*C ≤ C^(5*2) := by
    have h₁ := pow_le_pow_right₀ (by linarith : 1 ≤ C) (by decide : 2 ≤ 5*2)
    nlinarith only [hc,h₁]
  linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg θ),hs,
    mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := θ)) cp.le]

theorem far_cos (hc : 10000 ≤ C) (hθ : |θ| ≤ 1/C^5) (hθ' : 1/C^10 ≤ |θ|) :
    1 ≤ 8*C^20*(1-Real.cos θ) := by
  have cp : 0 < C := by linarith
  have h₁ : 1/C^5 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by linarith)
  have ha : |θ| ≤ Real.pi := by linarith only [hθ,h₁,Real.one_le_pi_div_two]
  have hs := pow_le_pow_left₀ (by positivity) hθ' 2
  rw [sq_abs,div_pow,one_pow,← pow_mul,div_le_iff₀ (by positivity)] at hs
  have h₂ : 1/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2]
  have h₃ : θ^2 ≤ 8*(1-Real.cos θ) := by
    linarith only [Real.cos_le_one_sub_mul_cos_sq ha,mul_le_mul_of_nonneg_right h₂ (sq_nonneg θ)]
  exact hs.trans (by rw [show 10*2 = 20 by decide];linarith only
    [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ C^20 by positivity)])

end
end Unlayered.Annulus
