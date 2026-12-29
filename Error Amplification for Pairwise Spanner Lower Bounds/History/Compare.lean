import History.Round
namespace History

/-- x is log_N X. The output lower bound is from subset_bound. -/
noncomputable def subsetPower (k x : ℝ) := (k-1+2*x)/k

theorem subset_rates {k x : ℝ} (hk : 2 ≤ k) (lo : 1/2 ≤ x) (hi : x < 1)
    (front : 11-k < (19-k)*x) :
    10/11 + x*(k+3)/(11*k) < subsetPower k x ∧
    9/11 + x*(2*k+4)/(11*k) < subsetPower k x ∧
    x*(1+1/k) < subsetPower k x ∧
    x+1/k ≤ subsetPower k x ∧
    (2 < k → x+1/k < subsetPower k x) ∧
    (subsetPower k x - (2/3 + x*(k+3)/(3*k)) = (k-3)*(1-x)/(3*k)) := by
  have p : 0 < k := by linarith
  have a : 0 < (k-1)*(1-x) := mul_pos (by linarith) (by linarith)
  have b : 0 ≤ (k-2)*(1-x) := mul_nonneg (by linarith) (by linarith)
  have g : 0 < 2*k-11+(18-2*k)*x := by nlinarith
  unfold subsetPower
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · intro h
    have := mul_pos (sub_pos.mpr h) (sub_pos.mpr hi)
    field_simp; linarith
  · field_simp; ring

theorem above_ce {k x : ℝ} (hk : 2 ≤ k) (hi : x < 1)
    (lo : 9/17 < x ∨ (3 ≤ k ∧ 1/2 < x)) :
    11-k < (19-k)*x := by
  rcases lo with lo|⟨h,lo⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hi.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi.le)]

end History
