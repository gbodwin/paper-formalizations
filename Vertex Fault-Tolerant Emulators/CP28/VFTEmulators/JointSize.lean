import VFTEmulators.JointMoment

namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ} {four : Bool}
local notation "n₀" => Fintype.card V

theorem pairCount (U : Type) [Fintype U] : (coins U).card ≤ Fintype.card U^2 := by
  unfold coins
  apply (card_filter_le _ _).trans
  rw [card_univ]
  simpa [pow_two] using Fintype.card_le_of_surjective _ (@Sym2.mk_surjective U)

omit [DecidableEq V] in
theorem massBudget (four : Bool) (d : ℕ) (hn : 2 ≤ n₀) :
    ((coins V).card:ℝ)*chance four n₀ d ≤ 12*d*n₀*Real.log n₀ := by
  have nn : 0 ≤ Real.log n₀ := by linarith [logHalf hn]
  have u : (coeff four:ℝ) ≤ 12 := by cases four <;> norm_num [coeff]
  have a : ((coins V).card:ℝ) ≤ (n₀:ℝ)^2 := by exact_mod_cast pairCount V
  refine (mul_le_mul a (min_le_right 1 (raw four n₀ d))
    (le_min zero_le_one (rawPos four d hn)) (by positivity)).trans ?_
  rw [raw,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right u
    (show 0 ≤ (n₀:ℝ)^2*d*Real.log n₀ by positivity)]

theorem sizeTail (four : Bool) (hn : 2 ≤ n₀) (hd : 1 ≤ d) :
    1-1/(n₀:ℝ)^2 ≤ prob (coins V) (chance four n₀ d)
      (fun A => (A.card:ℝ) ≤ 28*d*n₀*Real.log n₀) := by
  apply le_trans _ (mgf (le_min zero_le_one (rawPos four d hn)) (min_le_left ..)
    (massBudget four d hn) _)
  apply sub_le_sub_left
  have eq : 1/(n₀:ℝ)^2 = Real.exp (-((↑(2:ℕ):ℝ)*Real.log n₀)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity),one_div]
  rw [eq]
  apply Real.exp_le_exp.mpr
  have a : (1:ℝ) ≤ (d:ℝ)*n₀ := by exact_mod_cast (show 1 ≤ d*n₀ by nlinarith)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ Real.log n₀ by linarith [logHalf hn])]

theorem edges (ok : Legal G d N) (A : Graph V) :
    (output N A).card ≤ n₀*d + A.card := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  have h := sum_le_card_nsmul (univ : Finset V)
    (fun x => ((N x).image fun y => s(x,y)).card) d (fun x _ =>
    card_image_le.trans ((ok x).2.le.trans (min_le_left ..)))
  rw [card_univ] at h
  exact h

end
end VFTEmulators.Bern
