import PublicGoods.Edges
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Counterexamples.Trap
open Economy
abbrev V := Vec (Fin 3)
def kink (x : V) := min (10*x 0) (min (15*x 1) (12*x 2))
def pair (a b c : ℝ) := (4 - (3*a-1)^2 + 4*b + c)/9
def pay (x : V) : V := fun i =>
  if i = 0 then pair (x 0) (x 1) (x 2) else
  if i = 1 then pair (x 1) (x 0) (x 2) else (15 + mass x + kink (x-1))/18

theorem kink_upper (x : V) : kink x ≤ 10*x 0 ∧ kink x ≤ 15*x 1 ∧ kink x ≤ 12*x 2 := by
  rw [← le_min_iff,← le_min_iff]
  exact le_rfl

theorem kink_mono : Monotone kink := by
  intro x y h
  exact min_le_min (mul_le_mul_of_nonneg_left (h 0) (by norm_num))
    (min_le_min (mul_le_mul_of_nonneg_left (h 1) (by norm_num))
      (mul_le_mul_of_nonneg_left (h 2) (by norm_num)))

theorem pair_bounds {a b c : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) : pair a b c ∈ Icc (0:ℝ) 1 := by
  have hq := mul_nonneg (show 0 ≤ 3*a+1 by linarith [ha.1]) (sub_nonneg.mpr ha.2)
  unfold pair
  constructor <;> linarith [hb.1,hb.2,hc.1,hc.2,sq_nonneg (3*a-1)]

theorem third_bounds {x : V} (hx : x ∈ Box) :
    (15 + mass x + kink (x-1))/18 ∈ Icc (0:ℝ) 1 := by
  have hl := kink_mono (sub_le_sub_right hx.1 (1:V))
  have hu := kink_mono (sub_le_sub_right hx.2 (1:V))
  rw [show kink (0-1) = -15 by norm_num [kink]] at hl
  rw [show kink (1-1) = 0 by norm_num [kink]] at hu
  have h0 := mass_strict.monotone hx.1
  have h1 := mass_strict.monotone hx.2
  rw [mass_zero] at h0
  rw [show mass (1:V) = 3 by norm_num [mass,Fin.sum_univ_three]] at h1
  constructor <;> linarith

theorem pair_concave (a b c d e f r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s=1) :
    r * pair a b c + s * pair d e f ≤ pair (r*a+s*d) (r*b+s*e) (r*c+s*f) := by
  have hh := mul_nonneg (mul_nonneg hr hs) (sq_nonneg (a-d))
  unfold pair
  rw [show s = 1-r by linarith] at hh ⊢
  linarith

theorem third_concave (x y : V) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s=1) :
    r * ((15+mass x+kink (x-1))/18) + s * ((15+mass y+kink (y-1))/18) ≤
      (15+mass (r • x+s • y)+kink (r • x+s • y-1))/18 := by
  obtain ⟨hx0,hx1,hx2⟩ := kink_upper (x-1)
  obtain ⟨hy0,hy1,hy2⟩ := kink_upper (y-1)
  have h : r * kink (x-1) + s * kink (y-1) ≤ kink (r • x+s • y-1) := by
    change _ ≤ min (10*((r • x+s • y-1) 0)) (min (15*((r • x+s • y-1) 1))
      (12*((r • x+s • y-1) 2)))
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,le_min_iff]
      at hx0 hx1 hx2 hy0 hy1 hy2 ⊢
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hx0 hr,mul_le_mul_of_nonneg_left hy0 hs],
      by linarith [mul_le_mul_of_nonneg_left hx1 hr,mul_le_mul_of_nonneg_left hy1 hs],
      by linarith [mul_le_mul_of_nonneg_left hx2 hr,mul_le_mul_of_nonneg_left hy2 hs]⟩
  have hm : mass (r • x+s • y) = r*mass x+s*mass y := by
    simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]
  linarith

def game : Economy (Fin 3) where
  u := pay
  range := by
    intro x hx
    have hh (i) : x i ∈ Icc (0:ℝ) 1 := ⟨hx.1 i,hx.2 i⟩
    have h (i) : pay x i ∈ Icc (0:ℝ) 1 := by
      fin_cases i
      · exact pair_bounds (hh 0) (hh 1) (hh 2)
      · exact pair_bounds (hh 1) (hh 0) (hh 2)
      exact third_bounds hx
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩
  cont := by
    apply Continuous.continuousOn
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [pay,pair,kink,mass,Fin.sum_univ_three] <;> fun_prop
  ext := by
    intro x y _ _ h i he
    have hs := mass_strict h
    have hm : x 0+x 1+x 2 < y 0+y 1+y 2 := by simpa only [mass,Fin.sum_univ_three] using hs
    fin_cases i
    · change x 0 = y 0 at he
      change pair (x 0) (x 1) (x 2) < pair (y 0) (y 1) (y 2)
      rw [he]; unfold pair; linarith [h.le 1]
    · change x 1 = y 1 at he
      change pair (x 1) (x 0) (x 2) < pair (y 1) (y 0) (y 2)
      rw [he]; unfold pair; linarith [h.le 0]
    exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le (add_lt_add_right hs 15)
      (kink_mono (sub_le_sub_right h.le 1))) (by norm_num : (0:ℝ) < 18)
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s hr hs he
    fin_cases i
    · exact pair_concave (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) r s hr hs he
    · exact pair_concave (x 1) (x 0) (x 2) (y 1) (y 0) (y 2) r s hr hs he
    exact third_concave x y r s hr hs he

end PublicGoods.Counterexamples.Trap

