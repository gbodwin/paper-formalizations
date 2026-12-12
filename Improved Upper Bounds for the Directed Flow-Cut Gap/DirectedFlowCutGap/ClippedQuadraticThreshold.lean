import DirectedFlowCutGap.ClippedQuadraticThinningFamily

/-! The maximum clipped mass after paying for the threshold is attained
at a crossing of the weight in the upper tail. -/
namespace DirectedFlowCutGap.ClippedQuadraticThreshold

open scoped BigOperators

noncomputable def score {ι : Type} (K : Finset ι) (q : ι → ℝ) (rate threshold : ℝ) : ℝ :=
  rate * (∑ e ∈ K, q e * min threshold (q e)) - threshold

theorem score_le_of_tail_crossing {ι : Type} (K : Finset ι) (q : ι → ℝ)
    {rate threshold : ℝ} (rateNonneg : 0 ≤ rate) (weights : ∀ e ∈ K, 0 ≤ q e)
    (strictTail : rate * (∑ e ∈ K.filter (fun e => threshold < q e), q e) ≤ 1)
    (weakTail : 1 ≤ rate * (∑ e ∈ K.filter (fun e => threshold ≤ q e), q e))
    (other : ℝ) : score K q rate other ≤ score K q rate threshold := by
  classical
  unfold score
  rcases le_total threshold other with ordered | ordered
  · let T := K.filter fun e => threshold < q e
    have deltas :
        (∑ e ∈ K, q e * min other (q e)) - (∑ e ∈ K, q e * min threshold (q e)) ≤
          (other - threshold) * (∑ e ∈ T, q e) := by
      dsimp only [T]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro e member
      by_cases tail : threshold < q e
      · rw [ite_eq_left tail, min_eq_left tail.le]
        have aux := mul_le_mul_of_nonneg_left (min_le_left other (q e)) (weights e member)
        linarith
      · have small := le_of_not_gt tail
        rw [ite_eq_right tail, min_eq_right small, min_eq_right (small.trans ordered), sub_self]
    have bounded := mul_le_mul_of_nonneg_left deltas rateNonneg
    have paid := mul_le_mul_of_nonneg_left strictTail (sub_nonneg.mpr ordered)
    linarith [show rate * ((other - threshold) * (∑ e ∈ T, q e)) =
        (other - threshold) * (rate * (∑ e ∈ T, q e)) by ring]
  · let T := K.filter fun e => threshold ≤ q e
    have deltas : (threshold - other) * (∑ e ∈ T, q e) ≤
        (∑ e ∈ K, q e * min threshold (q e)) - (∑ e ∈ K, q e * min other (q e)) := by
      dsimp only [T]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro e member
      by_cases tail : threshold ≤ q e
      · rw [ite_eq_left tail, min_eq_left tail, min_eq_left (ordered.trans tail)]
        ring_nf
        rfl
      · rw [ite_eq_right tail]
        apply sub_nonneg.mpr
        exact mul_le_mul_of_nonneg_left (min_le_min_right _ ordered) (weights e member)
    have bounded := mul_le_mul_of_nonneg_left deltas rateNonneg
    have paid := mul_le_mul_of_nonneg_left weakTail (sub_nonneg.mpr ordered)
    linarith [show rate * ((threshold - other) * (∑ e ∈ T, q e)) =
        (threshold - other) * (rate * (∑ e ∈ T, q e)) by ring]

end DirectedFlowCutGap.ClippedQuadraticThreshold
