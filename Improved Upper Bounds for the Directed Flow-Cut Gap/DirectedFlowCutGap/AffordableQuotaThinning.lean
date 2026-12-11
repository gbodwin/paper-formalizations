import DirectedFlowCutGap.FractionalQuotaRounding
import DirectedFlowCutGap.FractionalThinningMass

/-! Remove enough total weight while buying at most two copies of the
affordable price scale times the original fractional objective. -/
namespace DirectedFlowCutGap.AffordableQuotaThinning

open scoped BigOperators
open FractionalThinningMass (fraction quota_met fraction_nonneg fraction_le_one fraction_le_rate_mul)

variable {ι : Type}

theorem exists_deletion (items : Finset ι) (weight cost : ι → ℝ) {rate quota cardCap : ℝ}
    (ratePos : 0 < rate) (quotaPos : 0 < quota)
    (weights : ∀ i ∈ items, 0 ≤ weight i) (prices : ∀ i ∈ items, 0 ≤ cost i)
    (fullMass : 2 ≤ rate*(∑ i ∈ items, weight i)) (count : (items.card : ℝ) ≤ cardCap)
    (target : quota*(4*cardCap+2*rate*(∑ i ∈ items, weight i)) ≤ rate*(∑ i ∈ items, weight i)^2) :
    ∃ deleted ⊆ items, quota ≤ ∑ i ∈ deleted, weight i ∧
      ∑ i ∈ deleted, cost i ≤ 2*rate*(∑ i ∈ items, cost i*weight i) := by
  classical
  let U := ∑ i ∈ items, weight i
  let L := ∑ i ∈ items, cost i*weight i
  let selected := items.filter fun i => 0 < weight i ∧ cost i ≤ rate*L
  let excluded := items \ selected
  have Upos : 0 < U := by
    change 2 ≤ rate*U at fullMass
    by_contra! h
    have zero := mul_nonpos_of_nonneg_of_nonpos ratePos.le h
    linarith
  have Lnonneg : 0 ≤ L := Finset.sum_nonneg (fun i member => mul_nonneg (prices i member) (weights i member))
  have selectedSubset : selected ⊆ items := Finset.filter_subset _ _
  have excludedSubset : excluded ⊆ items := Finset.sdiff_subset
  have cheap (i : ι) (included : i ∈ selected) : 0 < weight i ∧ cost i ≤ rate*L :=
    (Finset.mem_filter.mp included).2
  have expensive (i : ι) (omitted : i ∈ excluded) (positive : 0 < weight i) : rate*L < cost i := by
    apply lt_of_not_ge
    intro affordable
    exact (Finset.mem_sdiff.mp omitted).2 (Finset.mem_filter.mpr ⟨excludedSubset omitted,positive,affordable⟩)
  have split : (∑ i ∈ excluded, weight i)+(∑ i ∈ selected, weight i) = U :=
    Finset.sum_sdiff selectedSubset
  have excludedBudget : rate*(∑ i ∈ excluded, weight i) ≤ 1 := by
    by_cases positive : 0 < L
    · have priceExcluded : (rate*L)*(∑ i ∈ excluded, weight i) ≤ L := by
        rw [Finset.mul_sum]
        calc
          _ ≤ ∑ i ∈ excluded, cost i*weight i := by
            apply Finset.sum_le_sum
            intro i omitted
            by_cases nonzero : 0 < weight i
            · exact mul_le_mul_of_nonneg_right (expensive i omitted nonzero).le nonzero.le
            · have zero : weight i = 0 := le_antisymm (le_of_not_gt nonzero) (weights i (excludedSubset omitted))
              simp [zero]
          _ ≤ L := Finset.sum_le_sum_of_subset_of_nonneg excludedSubset (fun i inside _ => mul_nonneg (prices i inside) (weights i inside))
      apply (mul_le_mul_iff_left₀ positive).mp
      calc
        (rate*(∑ i ∈ excluded, weight i))*L = (rate*L)*(∑ i ∈ excluded, weight i) := by ring
        _ ≤ 1*L := by simpa using priceExcluded
    · have Lzero : L = 0 := le_antisymm (le_of_not_gt positive) Lnonneg
      have allZero (i : ι) (omitted : i ∈ excluded) : weight i = 0 := by
        by_contra nonzero
        have positiveWeight := lt_of_le_of_ne (weights i (excludedSubset omitted)) (Ne.symm nonzero)
        have positivePrice := expensive i omitted positiveWeight
        rw [Lzero,mul_zero] at positivePrice
        have includedPrice : cost i*weight i ≤ L := Finset.single_le_sum (f := fun e => cost e*weight e)
          (fun e inside => mul_nonneg (prices e inside) (weights e inside)) (excludedSubset omitted)
        exact (not_lt_of_ge (Lzero ▸ includedPrice)) (mul_pos positivePrice positiveWeight)
      rw [Finset.sum_eq_zero allZero,mul_zero]
      exact zero_le_one
  have half : U ≤ 2*∑ i ∈ selected, weight i := by
    change 2 ≤ rate*U at fullMass
    apply (mul_le_mul_iff_left₀ ratePos).mp
    have splitCost := congrArg (fun q : ℝ => rate*q) split
    rw [mul_add] at splitCost
    nlinarith only [splitCost,excludedBudget,fullMass]
  have countSelected : (selected.card : ℝ) ≤ cardCap := by
    exact (Nat.cast_le.mpr (Finset.card_le_card selectedSubset)).trans count
  have mass := quota_met selected weight ratePos Upos (fun i member => (cheap i member).1.le) half countSelected target
  obtain ⟨deleted,deletionSubset,removed,costBound⟩ := FractionalQuotaRounding.round selected weight cost
    (fun i => fraction rate (weight i)) quota (rate*L) quotaPos (fun e member => (cheap e member).1)
    (fun e member => prices e (selectedSubset member))
    (fun e member => ⟨fraction_nonneg ratePos.le (cheap e member).1.le,fraction_le_one ratePos.le (cheap e member).1.le⟩)
    (fun e member => (cheap e member).2) mass
  refine ⟨deleted,deletionSubset.trans selectedSubset,removed,costBound.trans ?_⟩
  have totalFraction : (∑ i ∈ selected, cost i*fraction rate (weight i)) ≤ rate*L := by
    calc
      _ ≤ ∑ i ∈ selected, rate*(cost i*weight i) := by
        apply Finset.sum_le_sum
        intro i included
        calc
          _ ≤ cost i*(rate*weight i) := mul_le_mul_of_nonneg_left (fraction_le_rate_mul ratePos.le (cheap i included).1.le)
            (prices i (selectedSubset included))
          _ = _ := by ring
      _ ≤ rate*L := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg selectedSubset
          (fun i inside _ => mul_nonneg (prices i inside) (weights i inside))) ratePos.le
  linarith

end DirectedFlowCutGap.AffordableQuotaThinning
