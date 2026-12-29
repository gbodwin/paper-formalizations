import Unlayered.Shell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Unlayered.Annulus
open Outer Finset Base
noncomputable section
variable {t : ℝ} {p q : Point} {W : Finset Point}
def angle (p : Point) := Real.arctan (slope p)

theorem Suitable.angle_range (h : Suitable t p) : 0 ≤ angle p ∧ angle p ≤ Real.pi/4 := by
  rw [angle,Real.arctan_nonneg,← Real.arctan_one,Real.arctan_le_arctan_iff]
  exact h.slope_range

theorem arctan_lower {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x-y| ≤ 4*|Real.arctan x-Real.arctan y| := by
  have aux {z : ℝ} (h : 0 ≤ z ∧ z ≤ 1) : Real.sqrt (1+z^2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith only [pow_le_pow_left₀ h.1 h.2 2]
  let a := Real.sqrt (1+x^2)
  let b := Real.sqrt (1+y^2)
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := by unfold b;positivity
  have h : Real.sin (Real.arctan x-Real.arctan y) = (x-y)/(a*b) := by
    rw [Real.sin_sub,Real.sin_arctan,Real.sin_arctan,Real.cos_arctan,Real.cos_arctan]
    change x/a*(1/b) - 1/a*(y/b) = _
    field_simp
  have ht := Real.abs_sin_le_abs (x := Real.arctan x-Real.arctan y)
  rw [h,abs_div,abs_of_pos (mul_pos ha hb),div_le_iff₀ (by positivity)] at ht
  rw [mul_comm 4]
  exact ht.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul (aux hx) (aux hy) hb.le (by norm_num)).trans (by norm_num)) (abs_nonneg _))

theorem Shell.angular (h : Shell t W) (hp : p ∈ W) (hq : q ∈ W) (hne : p ≠ q) :
    6/t^2 ≤ |angle p - angle q| := by
  have h₁ := (h.separated p hp q hq hne).trans
    (arctan_lower (h.fits p hp).slope_range (h.fits q hq).slope_range)
  rw [show (24 : ℝ)/t^2 = 4*(6/t^2) by ring] at h₁
  exact le_of_mul_le_mul_left h₁ (by norm_num)

def sectorPoints (W : Finset Point) (a ψ : ℝ) :=
  W.filter fun p => a ≤ angle p ∧ angle p ≤ a+ψ

theorem Shell.sector_count (h : Shell t W) (a ψ : ℝ) (hψ : 0 ≤ ψ) :
    ((sectorPoints W a ψ).card : ℝ) ≤ 1+ψ*t^2/6 := by
  have ht : 0 < t := by linarith [h.large]
  have hs : sectorPoints W a ψ ⊆ W := filter_subset .. 
  rcases sector (sectorPoints W a ψ) angle
    (fun _ hp _ hq => h.angular (hs hp) (hs hq)) (le_add_of_nonneg_right hψ : a ≤ a+ψ)
    (fun _ hp => (mem_filter.mp hp).2) with hh|hh
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
    linarith
  · rw [hh,card_empty,Nat.cast_zero];positivity

/-- Lemma 7 with the necessary additive one in the uniform sector bound.
For sectors at least t⁻² wide this gives the stated order directly.
The strict dot-product bound is the positive-denominator form of projection. -/
theorem lemma7 (ht : 1000 ≤ t) :
    ∃ W : Finset Point, Strong (W : Set Point) ∧
      t^2 ≤ 63000000000000*(W.card : ℝ) ∧ (W.card : ℝ) ≤ t^2 ∧
      (∀ p ∈ W, t^3-1/t ≤ length p ∧ length p ≤ t^3) ∧
      (∀ a ψ : ℝ, 0 ≤ ψ → ((sectorPoints W a ψ).card : ℝ) ≤ 1+ψ*t^2/6) ∧
      ∀ p ∈ W, ∀ q ∈ W, p ≠ q → Outer.dot q p < Outer.sq q := by
  obtain ⟨W,h⟩ := shell ht
  exact ⟨W,h.strong,h.count,h.upper,fun p hp => ⟨(h.fits p hp).inner,(h.fits p hp).outer⟩,
    h.sector_count,fun _ hp _ hq => h.strict hp hq⟩
end
end Unlayered.Annulus
