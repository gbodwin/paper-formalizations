import Spanning.Sampler

/-! A finite outer loop with possible timeouts during an inner loop.
The timeout event can be correlated with the proposed orientation. -/
namespace Spanning.Sampling

def finished (good again : ℚ) : ℕ → ℚ
| 0 => 0
| k+1 => good + again * finished good again k

theorem finish_range {g r : ℚ} (hg : 0 ≤ g) (hr : 0 ≤ r) (one : g+r ≤ 1) (k : ℕ) :
    0 ≤ finished g r k ∧ finished g r k ≤ 1 := by
  induction k with
  | zero => simp [finished]
  | succ k ih =>
    rw [finished]
    exact ⟨add_nonneg hg (mul_nonneg hr ih.1),
      (add_le_add_right (mul_le_of_le_one_right hr ih.2) _).trans one⟩

theorem truncated_bound {g r p u : ℚ}
    (hg : 0 ≤ g) (hr : 0 ≤ r) (one : g+r ≤ 1)
    (p0 : 1/2 ≤ p) (p1 : p ≤ 1) (u0 : 0 ≤ u)
    (good : (1-u)*p ≤ g) (retry : (1-u)*(1-p) ≤ r) (k : ℕ) :
    1 - finished g r k ≤ (1-p)^k + 2*u := by
  induction k with
  | zero => rw [finished,pow_zero]; linarith
  | succ k ih =>
    let z := finished g r k
    have unit := finish_range hg hr one k
    have a : (1-u)*(1-p)*z ≤ r*z := mul_le_mul_of_nonneg_right retry unit.1
    have b := mul_le_mul_of_nonneg_left unit.2 (sub_nonneg.mpr p1)
    have c : p + (1-p)*z ≤ 1 := by dsimp only [z]; linarith
    have d := mul_le_mul_of_nonneg_left c u0
    have e := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p1)
    have f := mul_le_mul_of_nonneg_right p0 u0
    rw [finished,pow_succ]
    dsimp only [z] at a d
    linarith

theorem two_loops {g r p : ℚ}
    (hg : 0 ≤ g) (hr : 0 ≤ r) (one : g+r ≤ 1)
    (p0 : 1/2 ≤ p) (p1 : p ≤ 1) (k : ℕ)
    (good : (1-1/(2:ℚ)^k)*p ≤ g) (retry : (1-1/(2:ℚ)^k)*(1-p) ≤ r) :
    (1 - finished g r k) * 2^k ≤ 3 := by
  have pos : 0 < (2:ℚ)^k := pow_pos (by norm_num) _
  have bound := truncated_bound hg hr one p0 p1 (one_div_nonneg.mpr pos.le) good retry k
  have h := mul_le_mul_of_nonneg_right bound pos.le
  have u := (no_return _ p0 p1 k).2
  rw [add_mul,mul_assoc 2,one_div_mul_cancel pos.ne'] at h
  linarith

/-- Multiply by the conditional mass of completing the inner loop by time k.
This equality follows from the finite geometric sum for the specified slot. -/
theorem slot_by {p : ℚ} (p0 : 1/2 ≤ p) (a : ℚ) (k : ℕ) :
    returned p a k = (1-(1-p)^k)*(a/p) :=
  normalize _ _ (lt_of_lt_of_le (by norm_num) p0) _

theorem slot_multiplier {p : ℚ} (lo : 1/2 ≤ p) (hi : p ≤ 1) (k : ℕ) :
    1-1/(2:ℚ)^k ≤ 1-(1-p)^k ∧ 1-(1-p)^k ≤ 1 := by
  have h := no_return _ lo hi k
  have pos : 0 < (2:ℚ)^k := pow_pos (by norm_num) _
  exact ⟨sub_le_sub_left ((le_div_iff₀ pos).mpr h.2) _,sub_le_self _ h.1⟩

end Spanning.Sampling
