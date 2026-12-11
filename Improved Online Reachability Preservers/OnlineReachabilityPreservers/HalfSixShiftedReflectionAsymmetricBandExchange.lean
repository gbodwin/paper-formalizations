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

private theorem asymmetric_extend_two {L head tail x y : ℕ} :
    ∃ head' tail', asymmetricThresholdFits L head' tail' x ∧ asymmetricThresholdFits L head' tail' y ∧
      head' + tail' ≤ head + tail +
        (if asymmetricThresholdFits L head tail x then 0 else min x (L-x)) +
        (if asymmetricThresholdFits L head tail y then 0 else min y (L-y)) := by
  obtain ⟨h₁,t₁,headLe,tailLe,first,c₁⟩ := asymmetric_extend_one (L := L) (head := head) (tail := tail) (x := x)
  obtain ⟨h₂,t₂,headLe₂,tailLe₂,second,c₂⟩ := asymmetric_extend_one (L := L) (head := h₁) (tail := t₁) (x := y)
  refine ⟨h₂,t₂,asymmetricThresholdFits_mono headLe₂ tailLe₂ first,second,?_⟩
  have extension : (if asymmetricThresholdFits L h₁ t₁ y then 0 else min y (L-y)) ≤
      (if asymmetricThresholdFits L head tail y then 0 else min y (L-y)) := by
    by_cases fit : asymmetricThresholdFits L head tail y
    · simp [fit, asymmetricThresholdFits_mono headLe tailLe fit]
    · by_cases fit' : asymmetricThresholdFits L h₁ t₁ y <;> simp [fit,fit']
  omega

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
  let fitted := (if asymmetricThresholdFits L head tail x then X else 0) +
    (if asymmetricThresholdFits L head tail y then Y else 0)
  let exceptional := (if asymmetricThresholdFits L head tail x then 0 else X) +
    (if asymmetricThresholdFits L head tail y then 0 else Y)
  change ∃ head' tail', asymmetricThresholdFits L head' tail' x ∧ asymmetricThresholdFits L head' tail' y ∧
    min L (head'+tail') * len ≤ min (min L (head+tail)*len) fitted + exceptional
  by_cases useBand : min L (head+tail)*len ≤ fitted
  · rw [min_eq_left useBand]
    obtain ⟨h,t,fitX,fitY,bound⟩ := asymmetric_extend_two
      (L := L) (head := head) (tail := tail) (x := x) (y := y)
    refine ⟨h,t,fitX,fitY,?_⟩
    have clip : min L (h+t) ≤ min L (head+tail) +
        (if asymmetricThresholdFits L head tail x then 0 else min x (L-x)) +
        (if asymmetricThresholdFits L head tail y then 0 else min y (L-y)) := by
      by_cases sat : L ≤ head+tail
      · rw [min_eq_left sat]
        exact (min_le_left _ _).trans (by omega)
      · rw [min_eq_right (Nat.le_of_not_ge sat)]
        exact (min_le_right _ _).trans bound
    have boundPrice := Nat.mul_le_mul_right len clip
    rw [Nat.add_mul,Nat.add_mul] at boundPrice
    apply boundPrice.trans
    unfold exceptional
    by_cases xFits : asymmetricThresholdFits L head tail x <;>
      by_cases yFits : asymmetricThresholdFits L head tail y
    all_goals
      simp only [xFits,yFits,ite_true,ite_false, Nat.zero_mul,Nat.add_zero,Nat.zero_add]
      try rw [Nat.mul_comm (min x (L-x)) len]
      try rw [Nat.mul_comm (min y (L-y)) len]
      omega
  · rw [min_eq_right (Nat.le_of_not_ge useBand)]
    have exactTotal : fitted + exceptional = X + Y := by
      unfold fitted exceptional
      by_cases xFits : asymmetricThresholdFits L head tail x <;>
        by_cases yFits : asymmetricThresholdFits L head tail y <;> simp [xFits,yFits,Nat.add_comm]
    rw [exactTotal]
    obtain ⟨h,t,fitX,fitY,bound⟩ := asymmetric_extend_two
      (L := L) (head := 0) (tail := 0) (x := x) (y := y)
    refine ⟨h,t,fitX,fitY,?_⟩
    have simple : h+t ≤ min x (L-x) + min y (L-y) := by
      by_cases xFits : asymmetricThresholdFits L 0 0 x <;>
        by_cases yFits : asymmetricThresholdFits L 0 0 y <;> simp [xFits,yFits] at bound <;> omega
    calc
      _ ≤ (h+t)*len := Nat.mul_le_mul_right _ (min_le_right _ _)
      _ ≤ (min x (L-x) + min y (L-y))*len := Nat.mul_le_mul_right _ simple
      _ ≤ X + Y := by
        rw [Nat.add_mul, Nat.mul_comm (min x (L-x)) len, Nat.mul_comm (min y (L-y)) len]
        exact Nat.add_le_add priceX priceY

end OnlineReachabilityPreservers
