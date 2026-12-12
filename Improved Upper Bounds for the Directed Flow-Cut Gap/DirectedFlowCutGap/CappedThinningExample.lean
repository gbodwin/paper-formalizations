import DirectedFlowCutGap.CappedQuotaThinning
import Mathlib.Data.Fintype.Basic

/-! A uniform weighted example where the exact capped sum passes and the
previous cardinality-based sufficient quota bound fails. -/
namespace DirectedFlowCutGap.CappedQuotaThinning

open scoped BigOperators

theorem uniform_example :
    ((3 / 20 : ℝ) + (1 / 5) / 20 ≤
      ∑ _ : Fin 100, (1 / 100 : ℝ) * share 20 (1 / 100)) ∧
    ¬ ((3 / 20 : ℝ) * (4 * 100 + 2 * 20 * 1) ≤ 20 * 1 ^ 2) := by
  norm_num [share, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, min_def]

end DirectedFlowCutGap.CappedQuotaThinning
