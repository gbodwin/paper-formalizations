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

end OnlineReachabilityPreservers
