import OnlineReachabilityPreservers.HalfSixShiftedReflectionOptimalAsymmetricBandDebit

namespace OnlineReachabilityPreservers

/-- The tail threshold of a case can be paid by either side of a band. -/
def asymmetricThresholdFits (L head tail threshold : ℕ) : Prop :=
  threshold ≤ tail ∨ L - threshold ≤ head

instance (L head tail threshold : ℕ) : Decidable (asymmetricThresholdFits L head tail threshold) := by
  unfold asymmetricThresholdFits
  infer_instance

private theorem asymmetricThresholdFits_mono {L head tail head' tail' x : ℕ}
    (headLe : head ≤ head') (tailLe : tail ≤ tail') (fits : asymmetricThresholdFits L head tail x) :
    asymmetricThresholdFits L head' tail' x :=
  fits.imp (fun bound => bound.trans tailLe) (fun bound => bound.trans headLe)

private theorem asymmetric_extend_one {L head tail x : ℕ} :
    ∃ head' tail', head ≤ head' ∧ tail ≤ tail' ∧ asymmetricThresholdFits L head' tail' x ∧
      head' + tail' ≤ head + tail + if asymmetricThresholdFits L head tail x then 0 else min x (L-x) := by
  by_cases fits : asymmetricThresholdFits L head tail x
  · exact ⟨head,tail,le_rfl,le_rfl,fits,by simp [fits]⟩
  · by_cases cheaper : x ≤ L-x
    · refine ⟨head,max tail x,le_rfl,le_max_left _ _,Or.inl (le_max_right _ _),?_⟩
      rw [ite_eq_right fits, min_eq_left cheaper]
      omega
    · refine ⟨max head (L-x),tail,le_max_left _ _,le_rfl,Or.inr (le_max_right _ _),?_⟩
      rw [ite_eq_right fits, min_eq_right (by omega)]
      omega

open Finset
open scoped BigOperators

private theorem asymmetric_extend_finite {Case : Type*} [DecidableEq Case]
    (cases : Finset Case) (threshold : Case → ℕ) (L head tail : ℕ) :
    ∃ h t, head ≤ h ∧ tail ≤ t ∧
      (∀ a ∈ cases, asymmetricThresholdFits L h t (threshold a)) ∧
      h + t ≤ head + tail + ∑ a ∈ cases,
        if asymmetricThresholdFits L head tail (threshold a) then 0 else min (threshold a) (L-threshold a) := by
  induction cases using Finset.induction_on with
  | empty => exact ⟨head,tail,le_rfl,le_rfl,by simp,by simp⟩
  | @insert a rest outside inductionHypothesis =>
    obtain ⟨h,t,hGrow,tGrow,covers,price⟩ := inductionHypothesis
    obtain ⟨h',t',hStep,tStep,covered,added⟩ := asymmetric_extend_one
      (L := L) (head := h) (tail := t) (x := threshold a)
    refine ⟨h',t',hGrow.trans hStep,tGrow.trans tStep,?_,?_⟩
    · intro b here
      rcases mem_insert.mp here with rfl | old
      · exact covered
      · exact asymmetricThresholdFits_mono hStep tStep (covers _ old)
    · rw [sum_insert outside]
      have lesser : (if asymmetricThresholdFits L h t (threshold a) then 0 else min (threshold a) (L-threshold a)) ≤
          if asymmetricThresholdFits L head tail (threshold a) then 0 else min (threshold a) (L-threshold a) := by
        by_cases fits : asymmetricThresholdFits L head tail (threshold a)
        · simp [fits, asymmetricThresholdFits_mono hGrow tGrow fits]
        · rw [ite_eq_right fits]
          split <;> omega
      omega

private theorem exists_fullAsymmetricBand_le_band_add_individual_charge
    {Case : Type*} [DecidableEq Case] (cases : Finset Case) (threshold charge : Case → ℕ)
    (L head tail len : ℕ) (price : ∀ a ∈ cases, len * min (threshold a) (L-threshold a) ≤ charge a) :
    ∃ h t, (∀ a ∈ cases, asymmetricThresholdFits L h t (threshold a)) ∧
      min L (h+t)*len ≤ min L (head+tail)*len + ∑ a ∈ cases,
        if asymmetricThresholdFits L head tail (threshold a) then 0 else charge a := by
  let extra (a : Case) := if asymmetricThresholdFits L head tail (threshold a) then 0 else min (threshold a) (L-threshold a)
  obtain ⟨h,t,_,_,covers,extraBound⟩ := asymmetric_extend_finite cases threshold L head tail
  have clipped : min L (h+t) ≤ min L (head+tail) + ∑ a ∈ cases, extra a := by
    by_cases sat : L ≤ head+tail
    · rw [min_eq_left sat]
      exact (min_le_left _ _).trans (Nat.le_add_right _ _)
    · rw [min_eq_right (Nat.le_of_not_ge sat)]
      exact (min_le_right _ _).trans extraBound
  refine ⟨h,t,covers,(Nat.mul_le_mul_right len clipped).trans ?_⟩
  rw [Nat.add_mul, sum_mul]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro a on
  by_cases fits : asymmetricThresholdFits L head tail (threshold a)
  · simp [extra,fits]
  · simp only [extra,fits,ite_false]
    rw [Nat.mul_comm]
    exact price a on

/-- For any finite set of uniformly thresholded comparison groups, the cheapest
mixed repair can be replaced by a full-band repair when each group's charge
covers the shorter band that fits the group. -/
theorem exists_fullAsymmetricBand_le_finiteCaseDebit
    {Case : Type*} [DecidableEq Case] (cases : Finset Case) (threshold charge : Case → ℕ)
    (L head tail len : ℕ) (price : ∀ a ∈ cases, len * min (threshold a) (L-threshold a) ≤ charge a) :
    let fitted := ∑ a ∈ cases, if asymmetricThresholdFits L head tail (threshold a) then charge a else 0
    let exceptional := ∑ a ∈ cases, if asymmetricThresholdFits L head tail (threshold a) then 0 else charge a
    ∃ h t, (∀ a ∈ cases, asymmetricThresholdFits L h t (threshold a)) ∧
      min L (h+t)*len ≤ min (min L (head+tail)*len) fitted + exceptional := by
  let fitted := ∑ a ∈ cases, if asymmetricThresholdFits L head tail (threshold a) then charge a else 0
  let exceptional := ∑ a ∈ cases, if asymmetricThresholdFits L head tail (threshold a) then 0 else charge a
  change ∃ h t, (∀ a ∈ cases, asymmetricThresholdFits L h t (threshold a)) ∧
    min L (h+t)*len ≤ min (min L (head+tail)*len) fitted + exceptional
  by_cases buyBand : min L (head+tail)*len ≤ fitted
  · rw [min_eq_left buyBand]
    exact exists_fullAsymmetricBand_le_band_add_individual_charge cases threshold charge L head tail len price
  · rw [min_eq_right (Nat.le_of_not_ge buyBand)]
    have total : fitted + exceptional = ∑ a ∈ cases, charge a := by
      dsimp only [fitted,exceptional]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      by_cases fit : asymmetricThresholdFits L head tail (threshold a) <;> simp [fit]
    rw [total]
    obtain ⟨h,t,covers,cost⟩ := exists_fullAsymmetricBand_le_band_add_individual_charge
      cases threshold charge L 0 0 len price
    refine ⟨h,t,covers,cost.trans ?_⟩
    simp only [Nat.add_zero, Nat.min_zero, Nat.zero_mul, Nat.zero_add]
    apply sum_le_sum
    intro a _
    split <;> simp

/-- If each individual comparison charge can pay for the shorter of
its two bands, there is a band covering both comparisons with no
larger debit than the best selection at the prescribed widths. -/
theorem exists_fullAsymmetricBand_le_twoCaseDebit
    {L head tail x y len X Y : ℕ}
    (priceX : len * min x (L-x) ≤ X) (priceY : len * min y (L-y) ≤ Y) :
    let fitted := (if asymmetricThresholdFits L head tail x then X else 0) +
      (if asymmetricThresholdFits L head tail y then Y else 0)
    let exceptional := (if asymmetricThresholdFits L head tail x then 0 else X) +
      (if asymmetricThresholdFits L head tail y then 0 else Y)
    ∃ head' tail', asymmetricThresholdFits L head' tail' x ∧ asymmetricThresholdFits L head' tail' y ∧
      min L (head'+tail') * len ≤ min (min L (head+tail)*len) fitted + exceptional := by
  let threshold (b : Bool) := if b then x else y
  let charge (b : Bool) := if b then X else Y
  have price (b : Bool) (_ : b ∈ (univ : Finset Bool)) :
      len * min (threshold b) (L-threshold b) ≤ charge b := by
    cases b
    · exact priceY
    · exact priceX
  obtain ⟨h,t,covers,bound⟩ := exists_fullAsymmetricBand_le_finiteCaseDebit
    univ threshold charge L head tail len price
  refine ⟨h,t,covers true (mem_univ _),covers false (mem_univ _),?_⟩
  simpa only [Fintype.sum_bool, threshold, charge, Bool.false_eq_true, ite_false, ite_true] using bound

end OnlineReachabilityPreservers
