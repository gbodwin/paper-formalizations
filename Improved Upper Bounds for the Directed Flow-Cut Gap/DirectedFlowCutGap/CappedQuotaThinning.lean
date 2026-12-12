import DirectedFlowCutGap.FractionalQuotaRounding
import DirectedFlowCutGap.FractionalThinningMass

/-! A capped weighted sum certifies affordable removal without a cardinality bound. -/
namespace DirectedFlowCutGap.CappedQuotaThinning

open scoped BigOperators

variable {ι : Type}

noncomputable def share (rate weight : ℝ) : ℝ := min 1 (rate * weight)

theorem exists_deletion_with_shares (items : Finset ι) (weight cost fraction : ι → ℝ) {rate quota cap : ℝ}
    (ratePos : 0 < rate) (quotaPos : 0 < quota) (capNonneg : 0 ≤ cap)
    (weights : ∀ i ∈ items, 0 ≤ weight i) (prices : ∀ i ∈ items, 0 ≤ cost i)
    (fractions : ∀ i ∈ items, 0 ≤ fraction i ∧ fraction i ≤ 1)
    (rateBound : ∀ i ∈ items, fraction i ≤ rate * weight i)
    (caps : ∀ i ∈ items, fraction i ≤ cap)
    (mass : quota + cap / rate ≤ ∑ i ∈ items, weight i * fraction i) :
    ∃ deleted ⊆ items, quota ≤ ∑ i ∈ deleted, weight i ∧
      ∑ i ∈ deleted, cost i ≤ 2 * rate * (∑ i ∈ items, cost i * weight i) := by
  classical
  let objective := ∑ i ∈ items, cost i * weight i
  let cheap := items.filter fun i => 0 < weight i ∧ cost i ≤ rate * objective
  let omitted := items \ cheap
  have objectiveNonneg : 0 ≤ objective :=
    Finset.sum_nonneg fun i hi => mul_nonneg (prices i hi) (weights i hi)
  have cheapSub : cheap ⊆ items := Finset.filter_subset _ _
  have omittedSub : omitted ⊆ items := Finset.sdiff_subset
  have cheapPrice (i : ι) (hi : i ∈ cheap) : 0 < weight i ∧ cost i ≤ rate * objective :=
    (Finset.mem_filter.mp hi).2
  have highPrice (i : ι) (hi : i ∈ omitted) (wi : 0 < weight i) : rate * objective < cost i := by
    exact lt_of_not_ge fun affordable =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨omittedSub hi, wi, affordable⟩)
  have omittedMass : (∑ i ∈ omitted, weight i) ≤ rate⁻¹ := by
    by_cases active : 0 < objective
    · have product : (rate * objective) * (∑ i ∈ omitted, weight i) ≤ objective := by
        rw [Finset.mul_sum]
        apply le_trans (Finset.sum_le_sum ?_)
        · exact Finset.sum_le_sum_of_subset_of_nonneg omittedSub
            (fun i hi _ => mul_nonneg (prices i hi) (weights i hi))
        · intro i hi
          by_cases wi : 0 < weight i
          · exact mul_le_mul_of_nonneg_right (highPrice i hi wi).le wi.le
          · have wz : weight i = 0 := le_antisymm (le_of_not_gt wi) (weights i (omittedSub hi))
            simp [wz]
      rw [← one_div]
      apply (le_div_iff₀ ratePos).2
      apply (mul_le_mul_iff_right₀ active).mp
      calc
        objective * ((∑ i ∈ omitted, weight i) * rate) =
            (rate * objective) * (∑ i ∈ omitted, weight i) := by ring
        _ ≤ objective := product
        _ = objective * 1 := (mul_one _).symm
    · have objectiveZero : objective = 0 := le_antisymm (le_of_not_gt active) objectiveNonneg
      have zeroWeight (i : ι) (hi : i ∈ omitted) : weight i = 0 := by
        have nonneg := weights i (omittedSub hi)
        by_contra wi
        have wp := lt_of_le_of_ne nonneg (Ne.symm wi)
        have pr := highPrice i hi wp
        rw [objectiveZero, mul_zero] at pr
        exact (not_lt_of_ge (objectiveZero ▸ Finset.single_le_sum
          (f := fun e => cost e * weight e) (fun e he => mul_nonneg (prices e he) (weights e he))
          (omittedSub hi))) (mul_pos pr wp)
      rw [Finset.sum_eq_zero zeroWeight]
      exact inv_nonneg.mpr ratePos.le
  have omittedQuota : (∑ i ∈ omitted, weight i * fraction i) ≤ cap / rate := by
    calc
      _ ≤ ∑ i ∈ omitted, cap * weight i := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right (caps i (omittedSub hi))
          (weights i (omittedSub hi))
      _ = cap * (∑ i ∈ omitted, weight i) := (Finset.mul_sum ..).symm
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left omittedMass capNonneg
  have cheapQuota : quota ≤ ∑ i ∈ cheap, weight i * fraction i := by
    have split := Finset.sum_sdiff (f := fun i => weight i * fraction i) cheapSub
    linarith
  obtain ⟨deleted, ds, removed, price⟩ :=
    FractionalQuotaRounding.round cheap weight cost fraction quota
      (rate * objective) quotaPos (fun i hi => (cheapPrice i hi).1)
      (fun i hi => prices i (cheapSub hi))
      (fun i hi => fractions i (cheapSub hi))
      (fun i hi => (cheapPrice i hi).2) cheapQuota
  have fractionPrice : (∑ i ∈ cheap, cost i * fraction i) ≤ rate * objective := by
    calc
      _ ≤ ∑ i ∈ cheap, rate * (cost i * weight i) := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ cost i * (rate * weight i) :=
            mul_le_mul_of_nonneg_left (rateBound i (cheapSub hi)) (prices i (cheapSub hi))
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg cheapSub
            (fun i hi _ => mul_nonneg (prices i hi) (weights i hi))) ratePos.le
  exact ⟨deleted, ds.trans cheapSub, removed, by linarith⟩

theorem exists_deletion (items : Finset ι) (weight cost : ι → ℝ) {rate quota cap : ℝ}
    (ratePos : 0 < rate) (quotaPos : 0 < quota) (capNonneg : 0 ≤ cap)
    (weights : ∀ i ∈ items, 0 ≤ weight i) (prices : ∀ i ∈ items, 0 ≤ cost i)
    (caps : ∀ i ∈ items, share rate (weight i) ≤ cap)
    (mass : quota + cap / rate ≤ ∑ i ∈ items, weight i * share rate (weight i)) :
    ∃ deleted ⊆ items, quota ≤ ∑ i ∈ deleted, weight i ∧
      ∑ i ∈ deleted, cost i ≤ 2 * rate * (∑ i ∈ items, cost i * weight i) := by
  refine exists_deletion_with_shares items weight cost (fun i => share rate (weight i))
    ratePos quotaPos capNonneg weights prices ?_ ?_ caps mass
  · intro i hi
    exact ⟨le_min (by norm_num) (mul_nonneg ratePos.le (weights i hi)), min_le_left ..⟩
  · intro i hi
    exact min_le_right ..

end DirectedFlowCutGap.CappedQuotaThinning
