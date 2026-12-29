import Unlayered.Tangent
namespace Unlayered.Annulus
noncomputable section
variable {t : ℝ} {a b c d : ℕ} {p q : Point}
def slope (p : Point) : ℝ := (p.2 : ℝ)/p.1

theorem sq_length (p : Point) : length p ^ 2 = (p.1 : ℝ)^2+(p.2 : ℝ)^2 :=
  Real.sq_sqrt (by positivity)

theorem horizontal (ht : 1000 ≤ t) (h : Normal t a b) (hp : Band t a b p) :
    t^3 ≤ 2*(p.1 : ℝ) := by
  have ht' : 0 < t := by linarith
  have hy : (p.2 : ℝ) ≤ t^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (le_add_of_nonneg_left (sq_nonneg (p.1 : ℝ))).trans
      ((sq_length p).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hp.outer 2))
  by_contra! hn
  have ha : 0 < (a : ℝ) := by linarith [h.1]
  have h₁ := mul_lt_mul_of_pos_left hn ha
  have h₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg b)
  have h₃ := mul_le_mul_of_nonneg_right h.2.1 (show 0 ≤ t^3 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h.2.2.2.1 (show 0 ≤ t^3 by positivity)
  linarith only [hp.projected,h₁,h₂,h₃,h₄,pow_le_pow_left₀ (by norm_num) ht 4]

theorem accuracy (ht : 1000 ≤ t) (h : Normal t a b) (hp : Band t a b p) :
    |slope p - (b : ℝ)/a| ≤ 4/t^2 := by
  have ht' : 0 < t := by linarith
  have ha : t ≤ (a : ℝ) := by linarith [h.1]
  have ha' := ht'.trans_le ha
  have hx := horizontal ht h hp
  have hx' : 0 < (p.1 : ℝ) := by linarith [pow_pos ht' 3]
  have h₁ := mul_le_mul hx ha ht'.le (by positivity)
  rw [slope,div_sub_div _ _ hx'.ne' ha'.ne',abs_div,abs_of_pos (mul_pos hx' ha'),
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm (p.2 : ℝ),mul_comm (p.1 : ℝ) (b : ℝ)]
  linarith only [mul_le_mul_of_nonneg_right hp.near (sq_nonneg t),h₁]

theorem shape (ht : 1000 ≤ t) (h : Normal t a b) (hp : Band t a b p) :
    0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 := by
  have ht' : 0 < t := by linarith
  have hx : 0 < (p.1 : ℝ) := by linarith [horizontal ht h hp,pow_pos ht' 3]
  have ha : 0 < (a : ℝ) := by linarith [h.1]
  have hb : 1/3200 ≤ (b : ℝ)/a := by
    rw [le_div_iff₀ ha];linarith [h.2.1,h.2.2.1]
  have hb' : (b : ℝ)/a ≤ 1/2 := by
    rw [div_le_iff₀ ha];linarith [h.1,h.2.2.2.1]
  have he : 4/t^2 ≤ 1/3200 := by
    rw [div_le_iff₀ (by positivity)];linarith [pow_le_pow_left₀ (by norm_num) ht 2]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (accuracy ht h hp)
  have hh : 0 ≤ slope p ∧ slope p ≤ 1 := by constructor <;> linarith
  rw [slope,le_div_iff₀ hx,div_le_iff₀ hx,zero_mul,one_mul] at hh
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩

theorem gap (ht : 1000 ≤ t) (h : Normal t a b) (h' : Normal t c d)
    (hp : Band t a b p) (hq : Band t c d q) (hs : a*d+128 ≤ c*b) :
    24/t^2 ≤ slope p - slope q := by
  have ht' : 0 < t := by linarith
  have ha : 0 < (a : ℝ) := by linarith [h.1]
  have hc : 0 < (c : ℝ) := by linarith [h'.1]
  have hs' : (a : ℝ)*d + 128 ≤ (c : ℝ)*b := by exact_mod_cast hs
  have hd : 32/t^2 ≤ (b : ℝ)/a - (d : ℝ)/c := by
    rw [div_sub_div _ _ ha.ne' hc.ne',div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ : (a : ℝ) ≤ 2*t := by linarith [h.2.1]
    have h₂ : (c : ℝ) ≤ 2*t := by linarith [h'.2.1]
    linarith only [mul_le_mul h₁ h₂ hc.le (by positivity),mul_le_mul_of_nonneg_right hs' (sq_nonneg t)]
  have he : 32/t^2 = 24/t^2+2*(4/t^2) := by ring
  linarith only [hd,he,(abs_le.mp (accuracy ht h hp)).1,(abs_le.mp (accuracy ht h' hq)).2]

end
end Unlayered.Annulus
