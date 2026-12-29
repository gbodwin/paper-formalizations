import Intervals.Weights
import Mathlib.Tactic.IntervalCases
noncomputable section
namespace PolynomialVFT.Interval
open Finset Real
open ArithmeticFunction hiding log

theorem common_sum (m i : ℕ) :
    F (m/i) = ∑ d ∈ Ioc 0 m, ((m/d/i : ℕ) : ℝ)*Λ d := by
  rw [expanded (Nat.div_le_self m i)]
  exact sum_congr rfl fun d _ => by rw [Nat.div_div_eq_div_mul,mul_comm i d,← Nat.div_div_eq_div_mul]

theorem below (m : ℕ) : lo m ≤ P m := by
  unfold lo lower
  simp only [common_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro d _
  simp only [← add_mul,← sub_mul]
  exact (mul_le_mul_of_nonneg_right (lo_step (m/d)) vonMangoldt_nonneg).trans (one_mul _).le

theorem early (n : ℕ) (hl : 1 ≤ n) (hu : n < 6) :
    upper (fun i => ((n/i : ℕ) : ℝ)) = 1 := by
  interval_cases n <;> norm_num [upper]

theorem above (m : ℕ) : P m ≤ hi m + P (m/6) := by
  have h : P (m/6) = ∑ d ∈ Ioc 0 m, if d ≤ m/6 then Λ d else 0 := by
    rw [← sum_filter]
    unfold P
    apply sum_congr _ (by intros; rfl)
    ext d
    simp only [mem_filter,mem_Ioc]
    omega
  unfold hi upper
  simp only [common_sum,h,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
  simp only [← add_mul,← sub_mul]
  split
  · exact le_add_of_nonneg_left (mul_nonneg (hi_step (m/d)) vonMangoldt_nonneg)
  · rename_i hx
    have ht := early (m/d) (Nat.div_pos h2 h1)
      ((Nat.div_lt_iff_lt_mul h1).mpr (by omega))
    change Λ d ≤ upper (fun i => ((m/d/i : ℕ) : ℝ)) * Λ d + 0
    rw [ht,one_mul,add_zero]
end PolynomialVFT.Interval
