import Unlayered.Slopes

namespace Unlayered.Annulus
open Outer
noncomputable section
variable {t : ℝ} {a b : ℕ} {p q : Point}

structure Suitable (t : ℝ) (p : Point) : Prop where
  inner : t^3-1/t ≤ length p
  outer : length p ≤ t^3
  bend : 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1
  wide : t^3 ≤ 2*(p.1 : ℝ)

theorem suitable (ht : 1000 ≤ t) (h : Normal t a b) (hp : Band t a b p) :
    Suitable t p := ⟨hp.inner,hp.outer,shape ht h hp,horizontal ht h hp⟩

theorem Suitable.slope_range (hp : Suitable t p) : 0 ≤ slope p ∧ slope p ≤ 1 := by
  have hx : 0 < (p.1 : ℝ) := by exact_mod_cast hp.bend.1
  rw [slope,le_div_iff₀ hx,div_le_iff₀ hx,zero_mul,one_mul]
  exact_mod_cast hp.bend.2

theorem Suitable.slope_eq (hp : Suitable t p) : (p.1 : ℝ)*slope p = p.2 := by
  have hx : 0 < (p.1 : ℝ) := by exact_mod_cast hp.bend.1
  rw [slope,mul_div_cancel₀ _ hx.ne']

theorem square (p : Point) : (Outer.sq p : ℝ) = length p ^ 2 := by
  rw [sq_length,Outer.sq]
  push_cast
  rfl

theorem spread (ht : 1000 ≤ t) (hp : Suitable t p) (hq : Suitable t q) :
    Outer.sq p - Outer.sq q ≤ ⌊2*t^2⌋ := by
  have ht' : 0 < t := by linarith
  have hn : 0 ≤ t^3-1/t := by
    have he : 1/t ≤ 1 := by rw [div_le_iff₀ ht'];linarith
    linarith only [he,pow_le_pow_left₀ (by norm_num) ht 3]
  rw [Int.le_floor,Int.cast_sub,square,square]
  have hid : (t^3-1/t)^2 = (t^3)^2 - 2*t^2 + (1/t)^2 := by field_simp;ring
  linarith only [pow_le_pow_left₀ (show 0 ≤ length p from Real.sqrt_nonneg _) hp.outer 2,
    pow_le_pow_left₀ hn hq.inner 2,hid,sq_nonneg (1/t)]

theorem chord_bound (ht : 1000 ≤ t) (hp : Suitable t p) (hq : Suitable t q)
    (h : 24/t^2 ≤ slope p - slope q) : ⌊2*t^2⌋ < Outer.sq (p-q) := by
  rw [Int.floor_lt,Outer.sq]
  simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_add,Int.cast_pow,Int.cast_sub]
  by_contra! hn
  have ht' : 0 < t := by linarith
  have h₁ : (p.2 : ℝ)-q.2 ≤ 2*t := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hn,sq_nonneg ((p.1 : ℝ)-q.1),sq_nonneg t]
  have h₂ : (q.1 : ℝ)-p.1 ≤ 2*t := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hn,sq_nonneg ((p.2 : ℝ)-q.2),sq_nonneg t]
  have h₃ := mul_le_mul h₂ hq.slope_range.2 hq.slope_range.1 (by positivity)
  have h₄ := mul_le_mul hp.wide h (by positivity) (by exact_mod_cast
    (show 0 ≤ 2*p.1 from mul_nonneg (by decide) hp.bend.1.le))
  have hid : t^3*(24/t^2) = 24*t := by field_simp
  linarith only [h₁,h₃,h₄,hid,hp.slope_eq,hq.slope_eq,ht']

theorem gap_chord (ht : 1000 ≤ t) (hp : Suitable t p) (hq : Suitable t q)
    (h : 24/t^2 ≤ |slope p - slope q|) : ⌊2*t^2⌋ < Outer.sq (p-q) := by
  rcases le_total (slope q) (slope p) with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
    exact chord_bound ht hp hq h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)] at h
    rw [show Outer.sq (p-q) = Outer.sq (q-p) by
      simp only [Outer.sq,Prod.fst_sub,Prod.snd_sub];ring]
    exact chord_bound ht hq hp h
end
end Unlayered.Annulus
