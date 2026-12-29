import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! L634–652. The elementary inequality holds on its stated domain.
It does not justify independence after conditioning. -/
namespace LocalError.Rate

theorem raw (x : ℝ) (hx : 1 ≤ x) :
    1 - 1 / Real.exp 1 ≤ 1 - (1 - 1 / x)^x ∧ 1 - (1 - 1 / x)^x ≤ 1 := by
  have hp : 0 < x := by linarith
  have hn : 0 ≤ 1 - 1 / x := sub_nonneg.mpr ((div_le_one hp).mpr hx)
  have h : 1 - 1 / x ≤ Real.exp (-(1 / x)) := by
    linarith [Real.add_one_le_exp (-(1 / x))]
  refine ⟨sub_le_sub_left ?_ _,sub_le_self _ (Real.rpow_nonneg hn x)⟩
  apply (Real.rpow_le_rpow hn h hp.le).trans
  rw [← Real.exp_mul,neg_mul,div_mul_cancel₀ _ hp.ne',Real.exp_neg,one_div]

/-- Uniform subsets of four vertices with fair coordinate choices.
The conditional success fraction is 7/11, below the raw 3/4. -/
theorem rejected :
    let rawSets := (Finset.univ : Finset (Fin 4)).powerset
    let keep := rawSets.filter (fun s => s.card ≤ 2)
    let hits := fun (S : Finset (Finset (Fin 4))) => S.filter (fun s => 0 ∈ s ∨ 1 ∈ s)
    rawSets.card = 16 ∧ (hits rawSets).card = 12 ∧ keep.card = 11 ∧ (hits keep).card = 7 ∧
    (hits keep).card * rawSets.card < (hits rawSets).card * keep.card := by
  decide

end LocalError.Rate
