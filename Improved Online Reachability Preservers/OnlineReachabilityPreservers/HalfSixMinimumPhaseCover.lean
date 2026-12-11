import OnlineReachabilityPreservers.HalfSixGroupedPhaseCharge

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- A cover of the shifted corner and opposite constraints at a
chosen profile, using only occupied input incidences. -/
def HalfSixJointPhaseCover {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) (mask : Finset (Fin r × Fin n)) : Prop :=
  mask ⊆ pieceIncidences rows univ ∧
    ShiftedContiguousOppositeCover rows L (fun i => (offset i).val) mask ∧
    ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      ((rows i).idxOf x+(offset i).val)/L ≠ ((rows i).idxOf y+(offset i).val)/L →
      (i,x) ∈ mask ∨ (i,y) ∈ mask

theorem halfSixJointPhaseMask_is_cover {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) :
    HalfSixJointPhaseCover rows offset (halfSixJointPhaseMask rows offset) :=
  ⟨filter_subset _ _,halfSixJointPhaseMask_covers rows offset⟩

private noncomputable def halfSixJointPhaseCovers {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) : Finset (Finset (Fin r × Fin n)) :=
  (pieceIncidences rows univ).powerset.filter (HalfSixJointPhaseCover rows offset)

private theorem halfSixJointPhaseMask_mem_covers {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) :
    halfSixJointPhaseMask rows offset ∈ halfSixJointPhaseCovers rows offset :=
  mem_filter.mpr ⟨mem_powerset.mpr (halfSixJointPhaseMask_is_cover rows offset).1,
    halfSixJointPhaseMask_is_cover rows offset⟩

/-- The smallest occupied incidence cover with the same sufficient
shifted corner and opposite constraints. -/
noncomputable def halfSixJointPhaseMinimumCoverCard {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) : ℕ :=
  ((halfSixJointPhaseCovers rows offset).image Finset.card).min'
    ⟨_, mem_image.mpr ⟨_,halfSixJointPhaseMask_mem_covers rows offset,rfl⟩⟩

theorem exists_halfSixJointPhaseMinimumCover {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) :
    ∃ mask, HalfSixJointPhaseCover rows offset mask ∧
      mask.card = halfSixJointPhaseMinimumCoverCard rows offset := by
  have on := min'_mem ((halfSixJointPhaseCovers rows offset).image Finset.card)
    ⟨_,mem_image.mpr ⟨_,halfSixJointPhaseMask_mem_covers rows offset,rfl⟩⟩
  obtain ⟨mask,existsCover,card⟩ := mem_image.mp on
  exact ⟨mask,(mem_filter.mp existsCover).2,card⟩

theorem halfSixJointPhaseMinimumCoverCard_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) {mask : Finset (Fin r × Fin n)}
    (cover : HalfSixJointPhaseCover rows offset mask) :
    halfSixJointPhaseMinimumCoverCard rows offset ≤ mask.card :=
  min'_le _ _ (mem_image.mpr ⟨mask,mem_filter.mpr ⟨mem_powerset.mpr cover.1, cover⟩,rfl⟩)

/-- Use a minimum shifted constraint cover in the rounded group
average, with the original support charges at the same scale. -/
noncomputable def halfSixGroupedRoundedMinimumCoverDebit {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (fixed : Fin r → Fin L) (group : Fin r → Fin c) : ℕ :=
  let N := Fintype.card (Fin c → Fin L)
  L*(∑ p : Fin c → Fin L, halfSixJointPhaseMinimumCoverCard rows (groupedHalfSixPhase fixed group p)) +
    N*(L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
      ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1))

theorem halfSixGroupedRoundedMinimumCoverDebit_le_phase_debit {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (fixed : Fin r → Fin L) (group : Fin r → Fin c) :
    halfSixGroupedRoundedMinimumCoverDebit rows D fixed group ≤
      halfSixGroupedRoundedPhaseDebit rows D fixed group := by
  unfold halfSixGroupedRoundedMinimumCoverDebit halfSixGroupedRoundedPhaseDebit
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  exact sum_le_sum fun p _ => halfSixJointPhaseMinimumCoverCard_le rows _
    (halfSixJointPhaseMask_is_cover rows (groupedHalfSixPhase fixed group p))

/-- A grouped rounded debit based on a minimum constraint cover
suffices for the same output-average caps and retention guarantee. -/
theorem regularization_list_output_average_half_six_of_grouped_minimum_cover
    {n p r c L D retention : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let N := Fintype.card (Fin c → Fin L)
      N*(L*M) + retention*halfSixGroupedRoundedMinimumCoverDebit rows D fixed group ≤ retention*(N*(L*M))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let N := Fintype.card (Fin c → Fin L)
  let V := univ.biUnion fun i => (rows i).toFinset
  let R := ∑ i, if rows i = [] then 0 else L+(rows i).length-1
  let Q (o : Fin r → Fin L) := occupiedShiftedHalfSixBlockCount rows L fun i => (o i).val
  let atProfile (t : Fin c → Fin L) := groupedHalfSixPhase fixed group t
  let C (t : Fin c → Fin L) :=
    halfSixJointPhaseMinimumCoverCard rows (atProfile t) + ((D-1)/4)*V.card + ((L-1)/4)*Q (atProfile t)
  have count : L*(∑ t, Q (atProfile t)) = N*R := by
    change L*(∑ t : Fin c → Fin L, Q (groupedHalfSixPhase fixed group t)) = _
    rw [← sum_grouped_rotated_phase_cost fixed group Q]
    calc
      _ = ∑ _ : Fin c → Fin L, R := by
        apply sum_congr rfl
        intro t _
        exact (sum_occupiedShiftedHalfSixBlockCount_rotated_common_offsets rows simple positive (atProfile t)).trans
          (sum_occupiedShiftedHalfSixBlockCount_common_offsets rows simple positive)
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,N]
  have exactCost : L*(∑ t, C t) = halfSixGroupedRoundedMinimumCoverDebit rows D fixed group := by
    simp only [C,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
    unfold halfSixGroupedRoundedMinimumCoverDebit
    change L*((∑ t, halfSixJointPhaseMinimumCoverCard rows (atProfile t))+((D-1)/4)*(N*V.card)+
      ((L-1)/4)*(∑ t, Q (atProfile t))) =
      L*(∑ t, halfSixJointPhaseMinimumCoverCard rows (atProfile t)) +
        N*(L*(((D-1)/4)*V.card)+((L-1)/4)*R)
    calc
      _ = L*(∑ t, halfSixJointPhaseMinimumCoverCard rows (atProfile t))+
          N*(L*(((D-1)/4)*V.card))+((L-1)/4)*(L*(∑ t, Q (atProfile t))) := by ring
      _ = _ := by rw [count]; ring
  have nonempty : Nonempty (Fin c → Fin L) := ⟨fun _ => ⟨0,positive⟩⟩
  have Npos : 0 < N := Fintype.card_pos
  obtain ⟨t,_,smallest⟩ := exists_min_image univ C ⟨fun _ => ⟨0,positive⟩,mem_univ _⟩
  have best : (N*L)*C t ≤ halfSixGroupedRoundedMinimumCoverDebit rows D fixed group := by
    have mean : N*C t ≤ ∑ u, C u := by
      calc
        _ = ∑ _ : Fin c → Fin L, C t := by simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,N]
        _ ≤ _ := sum_le_sum smallest
    rw [← exactCost]
    convert Nat.mul_le_mul_left L mean using 1
    ring
  have feasible : M + retention*C t ≤ retention*M := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos Npos positive)
    have provided : N*(L*M)+retention*halfSixGroupedRoundedMinimumCoverDebit rows D fixed group ≤
        retention*(N*(L*M)) := debit
    calc
      (N*L)*(M+retention*C t) = N*(L*M)+retention*((N*L)*C t) := by ring
      _ ≤ N*(L*M)+retention*halfSixGroupedRoundedMinimumCoverDebit rows D fixed group :=
        Nat.add_le_add_left (Nat.mul_le_mul_left retention best) _
      _ ≤ retention*(N*(L*M)) := provided
      _ = (N*L)*(retention*M) := by ring
  have support (i : Fin r) (v : Fin n) (on : v ∈ rows i) : v ∈ V :=
    mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr on⟩
  have rowFit := shiftedHalfSix_every_phase_fits_sparse_row_support rows simple positive (atProfile t) rowSupport width
  obtain ⟨mask,⟨_,opposites,corners⟩,cost⟩ := exists_halfSixJointPhaseMinimumCover rows (atProfile t)
  obtain ⟨v,vFits,q,qFits,clean,valid,safe,keeps,upper,caps⟩ :=
    regularization_list_output_average_half_six_of_shifted_contiguous_cover_rounded
      rows simple half (fun i => (atProfile t i).val) positive rowFit V support degree mask opposites corners
  rw [cost] at keeps
  have base : M ≤ (∑ i, (clean i).length) + C t := keeps
  have scaled := Nat.mul_le_mul_left retention base
  rw [Nat.mul_add] at scaled
  have enough : M ≤ retention*(∑ i, (clean i).length) := by omega
  exact ⟨v,vFits,q,qFits,clean,valid,safe,enough,upper,caps⟩

end OnlineReachabilityPreservers
