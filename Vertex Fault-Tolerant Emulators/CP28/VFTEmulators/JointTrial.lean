import VFTEmulators.JointScale
import VFTEmulators.JointUnion
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {α : Type} [DecidableEq α] {n d f : ℕ} {four : Bool}
theorem trials {S T : Finset α} (hn : 2 ≤ n) (sub : T ⊆ S)
    (l : raw four n d < 1) (req : exponent f * n ≤ coeff four * d * T.card)
    {P : Finset α → Prop} (win : ∀ A, ¬Disjoint A T → P A) :
    1-1/(n:ℝ)^exponent f ≤ prob S (chance four n d) P := by
  rw [chance,min_eq_right l.le]
  apply le_trans _ (fromHits (rawPos four d hn) l.le sub win)
  apply sub_le_sub_left
  have a : (exponent f:ℝ)*n ≤ (coeff four:ℝ)*d*T.card := by exact_mod_cast req
  have b : (exponent f:ℝ)*Real.log n ≤ raw four n d * T.card := by
    unfold raw
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ Real.log n by linarith [logHalf hn])]
  have k : 1-raw four n d ≤ Real.exp (-(raw four n d)) := by
    linarith only [Real.add_one_le_exp (-(raw four n d))]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr l.le) k T.card).trans
  rw [← Real.exp_nat_mul,one_div]
  have eq : ((n:ℝ)^exponent f)⁻¹ = Real.exp (-((exponent f:ℝ)*Real.log n)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [eq]
  exact Real.exp_le_exp.mpr (by linarith only [b])

theorem fullTrial {S : Finset α} {a : α} (m : a ∈ S)
    (h : 1 ≤ raw four n d) {P : Finset α → Prop} (win : ∀ A, a ∈ A → P A) :
    1-1/(n:ℝ)^exponent f ≤ prob S (chance four n d) P := by
  rw [chance,min_eq_left h]
  have sub : ({a} : Finset α) ⊆ S := singleton_subset_iff.mpr m
  have z := fromHits (by norm_num : (0:ℝ) ≤ 1) le_rfl sub
    (P:=P) (fun A u => win A (by simpa using u))
  simp at z
  exact le_trans (sub_le_self _ (by positivity)) z

end
end VFTEmulators.Bern
