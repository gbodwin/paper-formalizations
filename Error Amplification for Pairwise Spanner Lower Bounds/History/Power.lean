import History.Pair
namespace History
open scoped Classical
noncomputable section

/-- Normalize log_N |P| to 1+z/k. The box has side L*T and the
frame scale is L^(d-1)*T^d. The direction scale is T^(d(d-1)/(d+1)).
The two log_N parameters are l = log_N L and t = log_N T. -/
def Rates (k z d l t : ℝ) : Prop :=
    let f := (d-1)*l+d*t
    let y := d*(d-1)/(d+1)*t
    0 < l ∧ 0 < t ∧ l+k*f = 1 ∧ y+k*f = 1+z/k ∧
    10/11+(1+z/k)*(k+3)/(11*(k+1)) < 1+y ∧
    9/11+(1+z/k)*(2*k+4)/(11*(k+1)) < 1+y ∧
    1+z/k < 1+y ∧ 1+y < 2/3+(1+z/k)*(k+3)/(3*(k+1))

lemma rates {k z d : ℝ} (hk : 1 ≤ k) (hz : 0 ≤ z) (hd : 3 ≤ d)
    (room : (d+1)*z < d-1) (low : d = 3 ∨ 1/4 ≤ z) :
    ∃ l t, Rates k z d l t := by
  have kp : 0 < k := by linarith
  have dp : 0 < d := by linarith
  have dm : 0 < d-1 := by linarith
  let c := (d+1)/(d-1)
  have c1 : 1 ≤ c := (le_div_iff₀ dm).mpr (by linarith)
  have cp : 0 < c := by linarith
  have cz : c*z < 1 := by
    unfold c
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ dm).mpr (by linarith)
  have z1 : z < 1 := by nlinarith
  let l := (1-c*z)/(1+k*(d-1+c))
  let y := l+z/k
  let t := c*y/d
  have lp : 0 < l := div_pos (by linarith) (by positivity)
  have yp : 0 < y := by unfold y; positivity
  have tp : 0 < t := by unfold t; positivity
  have leq : (1+k*(d-1+c))*l = 1-c*z := mul_div_cancel₀ _ (by positivity)
  have yeq : d*(d-1)/(d+1)*t = y := by
    unfold t c
    field_simp
  have n : l+k*((d-1)*l+d*t) = 1 := by
    have a : d*t = c*y := mul_div_cancel₀ _ dp.ne'
    rw [a]
    unfold y
    field_simp
    linarith
  have higher : 3*(k+1)*l < 2*(1-z) := by
    have e : 3*(k+1) < 2*(1+k*(d-1+c)) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right e lp, mul_le_mul_of_nonneg_right c1 hz]
  have bound : 2 < 11*(k+1)*l + 9*z := by
    rcases low with h|h
    · subst d
      have two : c = 2 := by unfold c; norm_num
      rw [two] at leq
      nlinarith
    · nlinarith [mul_pos (by linarith : 0 < k+1) lp]
  refine ⟨l,t,?_⟩
  unfold Rates
  dsimp only
  rw [yeq]
  refine ⟨lp,tp,n,?_,?_,?_,?_,?_⟩
  · unfold y; linarith
  · unfold y; field_simp
    nlinarith [mul_lt_mul_of_pos_right bound kp, mul_nonneg (sub_nonneg.mpr hk) hz]
  · unfold y; field_simp
    nlinarith [mul_lt_mul_of_pos_right bound kp]
  · unfold y; linarith
  · unfold y; field_simp
    nlinarith [mul_lt_mul_of_pos_right higher kp]

theorem dimensions {k z : ℝ} (hk : 1 ≤ k) (hz : 0 ≤ z) (hi : z < 1) :
    ∃ d : ℕ, 3 ≤ d ∧ ∃ l t, Rates k z d l t := by
  by_cases h : z < 1/4
  · refine ⟨3,le_rfl,?_⟩
    push_cast
    exact rates hk hz le_rfl (by linarith) (Or.inl rfl)
  obtain ⟨d,hd⟩ := exists_nat_gt ((1+z)/(1-z)+3)
  have p : 0 < 1-z := by linarith
  have big : 3 ≤ (d:ℝ) := by linarith [show 0 < (1+z)/(1-z) by positivity]
  have t := (div_lt_iff₀ p).mp (show (1+z)/(1-z) < d by linarith)
  exact ⟨d,by exact_mod_cast big,rates hk hz big (by linarith) (Or.inr (le_of_not_gt h))⟩
end
end History
