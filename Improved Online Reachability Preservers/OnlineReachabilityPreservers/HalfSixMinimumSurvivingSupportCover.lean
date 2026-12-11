import OnlineReachabilityPreservers.HalfSixMinimumPhaseCover

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- The rounded debit for a chosen shifted cover, using only vertex
and row supports that remain after erasure. -/
noncomputable def halfSixCoverSurvivingSupportCharge {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (offset : Fin r → Fin L)
    (cover : Finset (Fin r × Fin n)) : ℕ :=
  cover.card +
    ((D-1)/4)*(maskedShiftedHalfSixVertices rows (L := L) (fun i => (offset i).val) cover).card +
    ((L-1)/4)*(maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) cover).card

private noncomputable def halfSixFittingSurvivingCovers {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (p : ℕ) (offset : Fin r → Fin L) : Finset (Finset (Fin r × Fin n)) :=
  (pieceIncidences rows univ).powerset.filter fun cover =>
    HalfSixJointPhaseCover rows offset cover ∧
      (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) cover).card ≤ p

private theorem halfSixFittingSurvivingCovers_nonempty {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (p : ℕ) (offset : Fin r → Fin L) :
    (halfSixFittingSurvivingCovers rows p offset).Nonempty := by
  let all := pieceIncidences rows univ
  have inside i x (on : x ∈ rows i) : (i,x) ∈ all :=
    mem_pieceIncidences.mpr ⟨mem_univ _,on⟩
  have cover : HalfSixJointPhaseCover rows offset all :=
    ⟨Subset.rfl,fun i _ x _ _ forward _ _ _ => Or.inl (inside i x forward.1),
      fun i x _ corner _ => Or.inl (inside i x corner.before.1)⟩
  have empty j : maskedShiftedHalfSixBlocks rows (L := L) (fun i => (offset i).val) all j = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x on
    obtain ⟨inBlock,kept⟩ := List.mem_filter.mp on
    have present : x ∈ rows j.fst := by
      unfold shiftedHalfSixBlocks at inBlock
      exact (List.mem_filter.mp inBlock).1
    exact (of_decide_eq_true kept) (inside j.fst x present)
  have support : maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) all = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j on
    exact (Finset.mem_filter.mp on).2 (empty j)
  refine ⟨all,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,cover,?_⟩⟩
  rw [support,card_empty]
  exact Nat.zero_le _

/-- Minimize the complete surviving-support debit among covers
whose masked split fits the row budget. -/
noncomputable def halfSixMinimumFittingSurvivingCharge {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (p D : ℕ) (offset : Fin r → Fin L) : ℕ :=
  ((halfSixFittingSurvivingCovers rows p offset).image (halfSixCoverSurvivingSupportCharge rows D offset)).min'
    ((halfSixFittingSurvivingCovers_nonempty rows p offset).image _)

theorem exists_halfSixMinimumFittingSurvivingCharge {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (p D : ℕ) (offset : Fin r → Fin L) :
    ∃ mask, HalfSixJointPhaseCover rows offset mask ∧
      (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) mask).card ≤ p ∧
      halfSixCoverSurvivingSupportCharge rows D offset mask = halfSixMinimumFittingSurvivingCharge rows p D offset := by
  have on := min'_mem
    ((halfSixFittingSurvivingCovers rows p offset).image (halfSixCoverSurvivingSupportCharge rows D offset))
    ((halfSixFittingSurvivingCovers_nonempty rows p offset).image _)
  obtain ⟨mask,eligible,charge⟩ := mem_image.mp on
  exact ⟨mask,(mem_filter.mp eligible).2.1,(mem_filter.mp eligible).2.2,charge⟩

theorem halfSixMinimumFittingSurvivingCharge_le {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (p D : ℕ) (offset : Fin r → Fin L)
    {mask : Finset (Fin r × Fin n)} (cover : HalfSixJointPhaseCover rows offset mask)
    (fits : (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) mask).card ≤ p) :
    halfSixMinimumFittingSurvivingCharge rows p D offset ≤ halfSixCoverSurvivingSupportCharge rows D offset mask :=
  min'_le _ _ (mem_image.mpr ⟨mask,mem_filter.mpr ⟨mem_powerset.mpr cover.1,cover,fits⟩,rfl⟩)

theorem halfSixMinimumFittingSurvivingCharge_le_prescribed {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (p D : ℕ) (offset : Fin r → Fin L)
    (fits : offset ∈ halfSixSurvivingPhaseAssignments rows L p) :
    halfSixMinimumFittingSurvivingCharge rows p D offset ≤ halfSixSurvivingPhaseCharge rows D offset :=
  halfSixMinimumFittingSurvivingCharge_le rows p D offset (halfSixJointPhaseMask_is_cover rows offset)
    (mem_filter.mp fits).2

/-- A phase family may use the least jointly feasible erasure and
surviving-support charge for each profile, even when the raw split
does not fit the row budget. -/
theorem regularization_list_output_average_half_six_of_minimum_surviving_charge
    {n p r D L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (allowed : Finset (Fin r → Fin L)) (nonempty : allowed.Nonempty)
    (debit : let M := ∑ i, (rows i).length
      (M:ℚ)+(retention:ℚ)*(𝔼 offset ∈ allowed, (halfSixMinimumFittingSurvivingCharge rows p D offset : ℚ)) ≤
        (retention*M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let mean := 𝔼 offset ∈ allowed, (halfSixMinimumFittingSurvivingCharge rows p D offset : ℚ)
  obtain ⟨offset,_,bound⟩ := exists_le_of_expect_le nonempty (show mean ≤ mean from le_rfl)
  obtain ⟨mask,⟨_,opposites,corners⟩,fits,charge⟩ :=
    exists_halfSixMinimumFittingSurvivingCharge rows p D offset
  obtain ⟨v,vf,q,qf,clean,simpleClean,safe,retains,upper,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_surviving_support
      rows simple half (fun i => (offset i).val) positive mask fits
      (fun x => (maskedShiftedHalfSixBlocks_degree_le rows (fun i => (offset i).val) mask x).trans (degree x))
      opposites corners
  let M := ∑ i, (rows i).length
  let C := ∑ i, (clean i).length
  have kept : M ≤ C+halfSixCoverSurvivingSupportCharge rows D offset mask := retains
  rw [charge] at kept
  have base : (M:ℚ) ≤ (C:ℚ)+(halfSixMinimumFittingSurvivingCharge rows p D offset : ℚ) := by exact_mod_cast kept
  have budget : (M:ℚ)+(retention:ℚ)*mean ≤ (retention:ℚ)*M := by exact_mod_cast debit
  have nonneg : (0:ℚ) ≤ retention := Nat.cast_nonneg _
  have scaled := mul_le_mul_of_nonneg_left base nonneg
  have cheaper := mul_le_mul_of_nonneg_left bound nonneg
  have enough : M ≤ retention*C := by
    exact_mod_cast (show (M:ℚ) ≤ (retention:ℚ)*C by nlinarith only [scaled,cheaper,budget])
  exact ⟨v,vf,q,qf,clean,simpleClean,safe,enough,upper,caps⟩


/-- Retained mass after deducting the two support fees. A signed value
also records covers for which the rounded fees exceed the retained mass. -/
noncomputable def halfSixCoverSurvivingSupportBalance {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (offset : Fin r → Fin L)
    (cover : Finset (Fin r × Fin n)) : ℤ :=
  let phase i := (offset i).val
  ((∑ j, (maskedShiftedHalfSixBlocks rows (L := L) phase cover j).length : ℕ) : ℤ) -
    ((((D-1)/4)*(maskedShiftedHalfSixVertices rows (L := L) phase cover).card +
      ((L-1)/4)*(maskedShiftedHalfSixOccupied rows (L := L) phase cover).card : ℕ) : ℤ)

theorem halfSixCoverSurvivingSupportBalance_add_charge {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (D : ℕ) (offset : Fin r → Fin L)
    {cover : Finset (Fin r × Fin n)} (occupied : cover ⊆ pieceIncidences rows univ) :
    halfSixCoverSurvivingSupportBalance rows D offset cover +
      halfSixCoverSurvivingSupportCharge rows D offset cover = (∑ i, (rows i).length : ℕ) := by
  have mass :
      ((∑ j, (maskedShiftedHalfSixBlocks rows (L := L) (fun i => (offset i).val) cover j).length : ℕ) : ℤ) +
        (cover.card : ℤ) = ((∑ i, (rows i).length : ℕ) : ℤ) := by
    exact_mod_cast maskedShiftedHalfSixBlocks_mass_add_mask_card (L := L)
      rows simple (fun i => (offset i).val) cover occupied
  calc
    _ = ((∑ j, (maskedShiftedHalfSixBlocks rows (L := L) (fun i => (offset i).val) cover j).length : ℕ) : ℤ) +
        (cover.card : ℤ) := by
      unfold halfSixCoverSurvivingSupportBalance halfSixCoverSurvivingSupportCharge
      dsimp only
      push_cast
      ring
    _ = _ := mass

/-- A minimum-charge fitting mask maximizes retained mass after the
support fees have been deducted. -/
theorem exists_halfSixMaximumFittingSurvivingBalance {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (p D : ℕ) (offset : Fin r → Fin L) :
    ∃ mask, HalfSixJointPhaseCover rows offset mask ∧
      (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) mask).card ≤ p ∧
      halfSixCoverSurvivingSupportBalance rows D offset mask =
        ((∑ i, (rows i).length : ℕ) : ℤ) - halfSixMinimumFittingSurvivingCharge rows p D offset ∧
      ∀ other, HalfSixJointPhaseCover rows offset other →
        (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) other).card ≤ p →
        halfSixCoverSurvivingSupportBalance rows D offset other ≤
          halfSixCoverSurvivingSupportBalance rows D offset mask := by
  obtain ⟨mask, cover, fits, charge⟩ := exists_halfSixMinimumFittingSurvivingCharge rows p D offset
  have exactMass := halfSixCoverSurvivingSupportBalance_add_charge rows simple D offset cover.1
  have optimal : halfSixCoverSurvivingSupportBalance rows D offset mask =
      ((∑ i, (rows i).length : ℕ) : ℤ) - halfSixMinimumFittingSurvivingCharge rows p D offset := by
    rw [charge] at exactMass
    omega
  refine ⟨mask, cover, fits, optimal, ?_⟩
  intro other valid fitting
  have compare : (halfSixMinimumFittingSurvivingCharge rows p D offset : ℤ) ≤
      halfSixCoverSurvivingSupportCharge rows D offset other := by
    exact_mod_cast halfSixMinimumFittingSurvivingCharge_le rows p D offset valid fitting
  have corrected := halfSixCoverSurvivingSupportBalance_add_charge rows simple D offset valid.1
  omega

/-- Constructing fitting covers with a large average retained balance
is enough for the rounded half-six cleaner. -/
theorem regularization_list_output_average_half_six_of_surviving_support_balance
    {n p r D L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (allowed : Finset (Fin r → Fin L)) (nonempty : allowed.Nonempty)
    (masks : (Fin r → Fin L) → Finset (Fin r × Fin n))
    (covers : ∀ offset ∈ allowed, HalfSixJointPhaseCover rows offset (masks offset))
    (fits : ∀ offset ∈ allowed,
      (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val) (masks offset)).card ≤ p)
    (retains : (∑ i, (rows i).length : ℕ) ≤ (retention:ℚ)*
      (𝔼 offset ∈ allowed, (halfSixCoverSurvivingSupportBalance rows D offset (masks offset) : ℚ))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let G := 𝔼 offset ∈ allowed, (halfSixCoverSurvivingSupportBalance rows D offset (masks offset) : ℚ)
  let C := 𝔼 offset ∈ allowed, (halfSixMinimumFittingSurvivingCharge rows p D offset : ℚ)
  have pointwise offset (on : offset ∈ allowed) :
      (halfSixCoverSurvivingSupportBalance rows D offset (masks offset) : ℚ) +
        (halfSixMinimumFittingSurvivingCharge rows p D offset : ℚ) ≤ (M:ℚ) := by
    have exactMass := halfSixCoverSurvivingSupportBalance_add_charge rows simple D offset (covers offset on).1
    have smaller : (halfSixMinimumFittingSurvivingCharge rows p D offset : ℤ) ≤
        halfSixCoverSurvivingSupportCharge rows D offset (masks offset) := by
      exact_mod_cast halfSixMinimumFittingSurvivingCharge_le rows p D offset (covers offset on) (fits offset on)
    have signed : halfSixCoverSurvivingSupportBalance rows D offset (masks offset) +
        (halfSixMinimumFittingSurvivingCharge rows p D offset : ℤ) ≤ (M:ℤ) := by
      dsimp only [M]
      omega
    exact_mod_cast signed
  have averaged := Finset.expect_le_expect pointwise
  rw [Finset.expect_add_distrib, Finset.expect_const nonempty] at averaged
  change G+C ≤ (M:ℚ) at averaged
  change (M:ℚ) ≤ (retention:ℚ)*G at retains
  have scaled := mul_le_mul_of_nonneg_left averaged (Nat.cast_nonneg retention : (0:ℚ) ≤ retention)
  apply regularization_list_output_average_half_six_of_minimum_surviving_charge rows simple half positive degree allowed nonempty
  change (M:ℚ)+(retention:ℚ)*C ≤ ((retention*M : ℕ) : ℚ)
  push_cast
  linarith

end OnlineReachabilityPreservers
