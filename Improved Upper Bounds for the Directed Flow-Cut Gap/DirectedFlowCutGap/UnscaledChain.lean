import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Theorem 33, printed pp. 31–32. A diagnostic for the proposed unscaled
update at factor one. For n = 2^m a chain has weights ε and 1−ε. Counts are
recorded in order (light, heavy). Both costs start at one and a tie selects
the light edge. This analysis concerns the recurrence, independently of
the graph reduction or any alternative sampler. -/
namespace FlowCutReview.UnscaledChain
open Filter
noncomputable section

def ε (m : ℕ) : ℝ := 1 / (2 * 2^m)
def factor (w : ℝ) : ℝ := 1 + 1 / w

theorem weights (m : ℕ) : 0 < ε m ∧ ε m ≤ 1 - ε m ∧ ε m + (1 - ε m) = 1 := by
  have h : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have bound : ε m ≤ 1/2 := by
    unfold ε
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨by unfold ε; positivity, by linarith, by ring⟩

theorem cheapest (m : ℕ) (a b : ℝ) :
    min a b ≤ a * ε m + b * (1 - ε m) := by
  obtain ⟨pos,small,_⟩ := weights m
  calc
    min a b = min a b * ε m + min a b * (1 - ε m) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (pos.le.trans small))

def counts (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | t+1 =>
    let r := counts m t
    if factor (ε m)^r.1 ≤ factor (1-ε m)^r.2 then (r.1+1,r.2) else (r.1,r.2+1)

theorem heavy_step {m q h : ℕ} (step : factor (1-ε m)^h < factor (ε m)^q) :
    h < (m+2)*q := by
  obtain ⟨pos,small,_⟩ := weights m
  have heavy : 2 ≤ factor (1-ε m) := by
    have := one_div_le_one_div_of_le (pos.trans_le small) (show 1-ε m ≤ 1 by linarith)
    unfold factor
    linarith
  have light : factor (ε m) ≤ 2^(m+2) := by
    have h1 : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    simp only [factor, ε, one_div, inv_inv, pow_add]
    linarith
  have bound : (2:ℝ)^h < 2^((m+2)*q) := by
    rw [pow_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num) heavy h)
      (lt_of_lt_of_le step (pow_le_pow_left₀ (by unfold factor; positivity) light q))
  exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).lt_iff_lt.mp bound

theorem invariant (m t : ℕ) :
    (counts m t).1 + (counts m t).2 = t ∧ (counts m t).2 ≤ (m+2)*(counts m t).1 := by
  induction t with
  | zero => simp [counts]
  | succ t ih =>
    rw [counts]
    split
    · simp only [Nat.mul_add, Nat.mul_one]
      omega
    · next h =>
      have le := heavy_step (lt_of_not_ge h)
      exact ⟨by omega,le⟩

theorem frequency (m t : ℕ) : t ≤ (m+3)*(counts m t).1 := by
  obtain ⟨sum,bound⟩ := invariant m t
  rw [show m+3 = (m+2)+1 by omega, Nat.add_mul, Nat.one_mul]
  omega

theorem eventual_threshold (C : ℝ) (nonneg : 0 ≤ C) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * (m:ℝ)^k * ε m * ((m:ℝ)+3) < 1 := by
  have limit := (tendsto_pow_const_div_const_pow_of_one_lt (k+1)
    (show (1:ℝ)<2 by norm_num)).const_mul (4*C)
  rw [mul_zero] at limit
  filter_upwards [limit.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop 1] with m bound hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  change 4*C*((m:ℝ)^(k+1) / (2:ℝ)^m) < 1 at bound
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_succ] at bound
  have aux : C * (m:ℝ)^k * ((m:ℝ)+3) ≤ C * (m:ℝ)^k * (4*m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold ε
  rw [mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
  linarith [show (0:ℝ) < 2^m by positivity]

/-- At every sufficiently large power-of-two graph size, the light-edge
frequency exceeds any specified polylogarithmic multiple of its weight,
simultaneously for every positive number of rounds. -/
theorem violates (C : ℝ) (nonneg : 0 ≤ C) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ t : ℕ, 0 < t →
      C * (m:ℝ)^k * ε m < ((counts m t).1:ℝ) / t := by
  filter_upwards [eventual_threshold C nonneg k] with m bound
  intro t pos
  have ht : (0:ℝ) < t := by exact_mod_cast pos
  have freq : (t:ℝ) ≤ ((m:ℝ)+3) * ((counts m t).1:ℝ) := by
    exact_mod_cast frequency m t
  have hε := (weights m).1
  rw [lt_div_iff₀ ht]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (m:ℝ)+3 by positivity)
  calc
    _ = C * (m:ℝ)^k * ε m * ((m:ℝ)+3) * t := by ring
    _ < 1 * t := mul_lt_mul_of_pos_right bound ht
    _ ≤ _ := by simpa only [one_mul] using freq

end
end FlowCutReview.UnscaledChain
