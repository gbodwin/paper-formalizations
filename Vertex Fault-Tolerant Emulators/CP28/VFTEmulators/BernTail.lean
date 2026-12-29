import VFTEmulators.BernFailure
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {α : Type} [DecidableEq α] {S T : Finset α} {p : ℝ}
theorem fromHits (hp : 0 ≤ p) (lp : p ≤ 1) (sub : T ⊆ S)
    {P : Finset α → Prop} (wins : ∀ A, ¬Disjoint A T → P A) :
    1-(1-p)^T.card ≤ prob S p P := by
  rw [← avoids sub,sub_le_iff_le_add]
  apply le_trans (total S p).ge
  unfold prob;rw [← sum_add_distrib]
  apply sum_le_sum
  intro A _
  by_cases h : Disjoint A T
  · by_cases a : P A
    · simp [a,h,nonneg S A hp lp]
    simp [a,h]
  simp [h,wins A h]
theorem surely (p : ℝ) (S : Finset α) {P : Finset α → Prop} (win : ∀ A, P A) :
    prob S p P = 1 := by
  have eq : P = fun _ => True := by ext A;simp [win A]
  rw [eq,total]

variable {n d f : ℕ}
omit [DecidableEq α] in
theorem expMiss (hn : 0 < n) (lp : p ≤ 1)
    (h : 3*(f:ℝ)*Real.log n ≤ p*T.card) :
    (1-p)^T.card ≤ 1/(n:ℝ)^(3*f) := by
  have a : 1-p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr lp) a T.card).trans
  rw [← Real.exp_nat_mul]
  have eq : 1/(n:ℝ)^(3*f) = Real.exp (-((↑(3*f : ℕ) : ℝ)*Real.log n)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity),one_div]
  rw [eq]
  apply Real.exp_le_exp.mpr
  push_cast;linarith
omit [DecidableEq α] in
theorem quota (hn : 0 < n) (cube : n*f ≤ d^3) (sz : d^2 ≤ 4*T.card) :
    3*(f:ℝ)*Real.log n ≤ rate n d*T.card := by
  have h : 3*f*n ≤ 12*d*T.card := by
    nlinarith only [cube,Nat.mul_le_mul_left d sz]
  have a : (3:ℝ)*f*n ≤ 12*d*T.card := by exact_mod_cast h
  unfold rate;rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have b := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  linarith only [mul_le_mul_of_nonneg_right a b]

end
end VFTEmulators.Bern
