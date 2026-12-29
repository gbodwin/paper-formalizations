import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The analytic estimate in Matoušek [51], Proposition 4.16.
Here t = cardinality divided by tolerance squared. -/
namespace PathDiscrepancy.Entropy
open Real

noncomputable def curve (t : ℝ) :=
  exp (-(1 / (4*t))) * (log (2 + √t) / log 2)

theorem decay {t : ℝ} (ht : 0 < t) :
    exp (-(1 / (4*t))) ≤ 122880*t^5 := by
  have h := Real.pow_div_factorial_le_exp (1/(4*t)) (show (0:ℝ) ≤ 1 / (4*t) by positivity) 5
  rw [Real.exp_neg]
  apply (inv_anti₀ (by positivity) h).trans
  rw [inv_div,div_pow,one_pow,div_div_eq_mul_div,div_one]
  norm_num [Nat.factorial,mul_pow]
  exact le_of_eq (by ring)

theorem curve_le {t : ℝ} (ht : 0 < t) :
    curve t ≤ 245760*t ∧ curve t ≤ 245760*t^5 := by
  have p2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h2 : 1/2 ≤ log 2 := by
    have v := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have root := Real.sqrt_nonneg t
  have arg : 0 < 2 + √t := by linarith
  have nonneg : 0 ≤ log (2 + √t) / log 2 := div_nonneg
    (Real.log_nonneg (by linarith)) p2.le
  rcases le_total t 1 with h|h
  · have cap : log (2 + √t) / log 2 ≤ 2 := by
      apply (div_le_iff₀ p2).mpr
      have sq : √t ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by simpa using h)
      have a := Real.log_le_log arg (show 2 + √t ≤ 2^2 by linarith)
      rw [Real.log_pow] at a
      simpa using a
    have b : curve t ≤ 245760*t^5 :=
      (mul_le_mul (decay ht) cap nonneg (by positivity)).trans_eq (by ring)
    exact ⟨b.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le h (by decide)) (by norm_num)),b⟩
  have sq : √t ≤ t := (Real.sqrt_le_left ht.le).mpr (by nlinarith)
  have cap : log (2 + √t) / log 2 ≤ 6*t := by
    apply (div_le_iff₀ p2).mpr
    nlinarith [Real.log_le_sub_one_of_pos arg]
  have e : exp (-(1 / (4*t))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))
  have b : curve t ≤ 245760*t :=
    (mul_le_mul e cap nonneg zero_le_one).trans (by linarith)
  exact ⟨b,b.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by norm_num))⟩

end PathDiscrepancy.Entropy
