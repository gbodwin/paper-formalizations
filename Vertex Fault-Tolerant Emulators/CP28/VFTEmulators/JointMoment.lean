import VFTEmulators.JointScale

namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {α : Type} [DecidableEq α] {p M : ℝ} {S : Finset α}
theorem moment (S : Finset α) (p : ℝ) :
    ∑ A ∈ S.powerset, mass S p A * (2:ℝ)^A.card = (1+p)^S.card := by
  have q := Finset.prod_add (fun _ : α => 2*p) (fun _ => 1-p) S
  simp only [prod_const,show 2*p+(1-p)=1+p by ring,mul_pow] at q
  rw [q]
  apply sum_congr rfl
  intro A _
  simp only [mass,prod_const];ring

theorem mgf (hp : 0 ≤ p) (lp : p ≤ 1) (mu : S.card*p ≤ M) (t : ℝ) :
    1-Real.exp (M-t/2) ≤ prob S p (fun A => (A.card:ℝ) ≤ t) := by
  have a : (1+p)^S.card ≤ Real.exp M := by
    refine le_trans ?_ (Real.exp_le_exp.mpr mu)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp p]) _
  have b : 1 ≤ prob S p (fun A => (A.card:ℝ) ≤ t) + (1+p)^S.card / Real.exp (t/2) := by
    rw [← moment S p,← total S p,div_eq_mul_inv,Finset.sum_mul]
    unfold prob;rw [← sum_add_distrib]
    apply sum_le_sum
    intro A _
    have w := nonneg S A hp lp
    simp only [ite_true]
    split
    · exact le_add_of_nonneg_right (by positivity)
    next h =>
      rw [zero_add,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ w
      have r : Real.exp (t/2) ≤ Real.exp ((A.card:ℝ)*Real.log 2) := by
        apply Real.exp_le_exp.mpr
        have l : (1:ℝ)/2 ≤ Real.log 2 := by simpa using logHalf (le_refl 2)
        linarith only [h,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) A.card)]
      rwa [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at r
  rw [sub_le_iff_le_add,Real.exp_sub]
  exact b.trans (add_le_add le_rfl (div_le_div_of_nonneg_right a (by positivity)))

end
end VFTEmulators.Bern
