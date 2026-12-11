import OnlineReachabilityPreservers.HalfSixShiftedConstraintPacking

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- Mark the first positions of every noninitial shifted block. -/
noncomputable def halfSixShiftedBoundarySeed {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) (span : ℕ) : Finset (Fin r × Fin n) :=
  (pieceIncidences rows univ).filter fun cell =>
    let shifted := (rows cell.1).idxOf cell.2 + (offset cell.1).val
    0 < shifted / L ∧ shifted % L < span

/-- A short forward comparison crossing a cut has its later
endpoint in the band after that cut. -/
theorem mem_halfSixShiftedBoundarySeed_of_short_crossing {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) (span : ℕ) (positive : 0 < L)
    {i : Fin r} {x y : Fin n} (forward : Before rows i x y)
    (cross : ((rows i).idxOf x + (offset i).val) / L ≠ ((rows i).idxOf y + (offset i).val) / L)
    (short : (rows i).idxOf y - (rows i).idxOf x ≤ span) :
    (i, y) ∈ halfSixShiftedBoundarySeed rows offset span := by
  let a := (rows i).idxOf x + (offset i).val
  let b := (rows i).idxOf y + (offset i).val
  have inc : a ≤ b := Nat.add_le_add_right forward.2.2.le _
  have ordered : a / L < b / L := (Nat.div_le_div_right inc).lt_of_ne cross
  have boundary : L * (a / L + 1) ≤ L * (b / L) := Nat.mul_le_mul_left L (Nat.succ_le_of_lt ordered)
  rw [Nat.mul_add, Nat.mul_one] at boundary
  have first := Nat.mod_add_div a L
  have second := Nat.mod_add_div b L
  have residue := Nat.mod_lt a positive
  have shiftGap : b - a ≤ span := by simpa only [a, b, Nat.add_sub_add_right] using short
  have previous : a < L * (b / L) := by omega
  have recovered := Nat.sub_add_cancel inc
  have small : b % L < span := by omega
  exact mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, forward.2.1⟩, Nat.zero_lt_of_lt ordered, small⟩

/-- A constraint is long if some forward comparison in its incidence
set crosses a cut with span exceeding the boundary band. -/
noncomputable def halfSixLongShiftedConstraints {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) (span : ℕ) : Finset (Finset (Fin r × Fin n)) :=
  (halfSixActiveShiftedConstraints rows offset).filter fun edge =>
    ∃ i x y, Before rows i x y ∧
      ((rows i).idxOf x + (offset i).val) / L ≠ ((rows i).idxOf y + (offset i).val) / L ∧
      span < (rows i).idxOf y - (rows i).idxOf x ∧ (i, x) ∈ edge ∧ (i, y) ∈ edge

/-- After the boundary seed, every unhit constraint has a long
forward crossing. -/
theorem halfSixResidualShiftedConstraints_subset_long_of_boundary_seed {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) (positive : 0 < L) (span : ℕ) :
    halfSixResidualShiftedConstraints rows offset (halfSixShiftedBoundarySeed rows offset span) ⊆
      halfSixLongShiftedConstraints rows offset span := by
  intro edge residual
  obtain ⟨active, disjoint⟩ := mem_filter.mp residual
  refine mem_filter.mpr ⟨active, ?_⟩
  have long {i x y} (forward : Before rows i x y)
      (cross : ((rows i).idxOf x + (offset i).val) / L ≠ ((rows i).idxOf y + (offset i).val) / L)
      (present : (i, y) ∈ edge) : span < (rows i).idxOf y - (rows i).idxOf x := by
    by_contra! short
    exact Finset.disjoint_left.mp disjoint present
      (mem_halfSixShiftedBoundarySeed_of_short_crossing rows offset span positive forward cross short)
  rcases mem_union.mp active with corner | opposite
  · obtain ⟨⟨i, x, y⟩, on,  rfl⟩ := mem_image.mp corner
    obtain ⟨role, cross⟩ := (mem_filter.mp on).2
    exact ⟨i, x, y, role.before, cross, long role.before cross (by simp), by simp, by simp⟩
  · obtain ⟨⟨i, j, x, y⟩, on,  rfl⟩ := mem_image.mp opposite
    obtain ⟨_, forward,_, cross, _⟩ := (mem_filter.mp on).2
    exact ⟨i, x, y,  forward, cross, long forward cross (by simp), by simp, by simp⟩

/-- Across one complete common phase cycle, each occupied incidence
is selected in at most the clipped band width many phases. -/
theorem sum_halfSixShiftedBoundarySeed_card_le {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L)
    (positive : 0 < L) (span : ℕ) :
    (∑ s : Fin L, (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card) ≤
      min L span * (∑ i, (rows i).length) := by
  let occupied := pieceIncidences rows univ
  let marked (cell : Fin r × Fin n) (s : Fin L) : Prop :=
    let a := (rows cell.1).idxOf cell.2 + (shiftedCommonHalfSixPhase origin s cell.1).val
    0 < a / L ∧ a % L < span
  have transpose :
      (∑ s : Fin L, (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card) =
        ∑ cell ∈ occupied, (univ.filter (marked cell)).card := by
    unfold halfSixShiftedBoundarySeed
    change (∑ s : Fin L, (occupied.filter fun cell => marked cell s).card) = _
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [transpose]
  have bound (cell : Fin r × Fin n) : (univ.filter (marked cell)).card ≤ min L span := by
    let a := (rows cell.1).idxOf cell.2 + (origin cell.1).val
    let band := range (min L span)
    have bandFit : ∀ k ∈ band, k < L := fun _ on => (mem_range.mp on).trans_le (min_le_left _ _)
    rw [← card_range (min L span), ← card_common_phases_with_residue_in a positive band bandFit]
    apply card_le_card
    intro s on
    have residue := (mem_filter.mp on).2.2
    change ((rows cell.1).idxOf cell.2 + (shiftedCommonHalfSixPhase origin s cell.1).val) % L < span at residue
    have phaseResidue :
        ((rows cell.1).idxOf cell.2 + (shiftedCommonHalfSixPhase origin s cell.1).val) % L = (a + s.val) % L := by
      dsimp only [shiftedCommonHalfSixPhase]
      rw [Nat.add_mod_mod]
      congr 1
      dsimp only [a]
      ac_rfl
    rw [phaseResidue] at residue
    exact mem_filter.mpr ⟨mem_univ _, mem_range.mpr (lt_min (Nat.mod_lt _ positive) residue)⟩
  calc
    _ ≤ ∑ _ ∈ occupied, min L span := sum_le_sum fun cell _ => bound cell
    _ = _ := by simp [occupied,pieceIncidences_card simple,Nat.mul_comm]

/-- For a fitted boundary seed, it suffices to bound disjoint
packings of the long shifted constraints. -/
theorem halfSixMinimumAdaptiveFittingCharge_le_boundary_and_long_packing {n p r L B : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (offset : Fin r → Fin L) (positive : 0 < L) (span : ℕ)
    (fits : (maskedShiftedHalfSixOccupied rows (L := L) (fun i => (offset i).val)
      (halfSixShiftedBoundarySeed rows offset span)).card ≤ p)
    (bound : ∀ packing ⊆ halfSixLongShiftedConstraints rows offset span,
      (packing : Set (Finset (Fin r × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    halfSixMinimumAdaptiveFittingCharge rows p offset ≤
      halfSixAdaptiveSurvivingCharge rows offset (halfSixShiftedBoundarySeed rows offset span) + 4 * B := by
  refine halfSixMinimumAdaptiveFittingCharge_le_seed_and_residual_packing rows simple offset _ (filter_subset _ _) fits ?_
  intro packing inside apart
  exact bound packing (inside.trans
    (halfSixResidualShiftedConstraints_subset_long_of_boundary_seed rows offset positive span)) apart

/-- Along a common phase cycle, the boundary debit has a uniform
incidence bound. The remaining adaptive fees and long packings can
be charged separately in the mean. -/
theorem regularization_list_output_average_half_six_of_boundary_and_long_packing
    {n p r L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (origin : Fin r → Fin L)
    (positive : 0 < L) (span : ℕ) (B : Fin L → ℕ)
    (fits : ∀ s : Fin L, (maskedShiftedHalfSixOccupied rows (L := L)
      (fun i => (shiftedCommonHalfSixPhase origin s i).val)
      (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span)).card ≤ p)
    (bound : ∀ s : Fin L, ∀ packing ⊆ halfSixLongShiftedConstraints rows
      (shiftedCommonHalfSixPhase origin s) span,
      (packing : Set (Finset (Fin r × Fin n))).PairwiseDisjoint id → packing.card ≤ B s)
    (debit : let M := ∑ i, (rows i).length
      (M : ℚ) + (retention : ℚ) * (((min L span * M : ℕ) : ℚ) / L +
        𝔼 s : Fin L, ((halfSixAdaptiveSurvivingCharge rows (shiftedCommonHalfSixPhase origin s)
          (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span) -
          (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card +
          4 * B s : ℕ) : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let phase := shiftedCommonHalfSixPhase origin
  let seed s := halfSixShiftedBoundarySeed rows (phase s) span
  let cost s := halfSixAdaptiveSurvivingCharge rows (phase s) (seed s)
  let extra s := cost s - (seed s).card + 4 * B s
  let minimum s := halfSixMinimumAdaptiveFittingCharge rows p (phase s)
  have seedBound : (𝔼 s : Fin L, ((seed s).card : ℚ)) ≤ ((min L span * M : ℕ) : ℚ) / L := by
    rw [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
    exact_mod_cast sum_halfSixShiftedBoundarySeed_card_le rows simple origin positive span
  have split (s : Fin L) : cost s + 4 * B s = (seed s).card + extra s := by
    have lower : (seed s).card ≤ cost s := by
      unfold cost halfSixAdaptiveSurvivingCharge
      dsimp only
      omega
    dsimp only [extra]
    omega
  have pointwise (s : Fin L) : (minimum s : ℚ) ≤ ((seed s).card : ℚ) + (extra s : ℚ) := by
    rw [← Nat.cast_add, ← split]
    exact_mod_cast halfSixMinimumAdaptiveFittingCharge_le_boundary_and_long_packing rows simple
      (phase s) positive span (fits s) (bound s)
  have compared : (𝔼 s : Fin L, (minimum s : ℚ)) ≤
      ((min L span * M : ℕ) : ℚ) / L + 𝔼 s : Fin L, (extra s : ℚ) := by
    have first : (𝔼 s : Fin L, (minimum s : ℚ)) ≤
        𝔼 s : Fin L, (((seed s).card : ℚ) + (extra s : ℚ)) :=
      Finset.expect_le_expect fun s _ => pointwise s
    have pieces : (𝔼 s : Fin L, (((seed s).card : ℚ) + (extra s : ℚ))) =
        (𝔼 s : Fin L, ((seed s).card : ℚ)) + (𝔼 s : Fin L, (extra s : ℚ)) :=
      Finset.expect_add_distrib univ (fun s : Fin L => ((seed s).card : ℚ)) (fun s => (extra s : ℚ))
    exact first.trans (pieces.trans_le (add_le_add seedBound le_rfl))
  have inhabited : (univ : Finset (Fin L)).Nonempty := ⟨⟨0, positive⟩, mem_univ _⟩
  obtain ⟨s, _, cheap⟩ := exists_le_of_expect_le inhabited compared
  apply regularization_list_output_average_half_six_of_minimum_adaptive_charge rows simple half
    {phase s} (singleton_nonempty _)
  change (M : ℚ) + (retention : ℚ) *
    (𝔼 o ∈ ({phase s} : Finset (Fin r → Fin L)),
      (halfSixMinimumAdaptiveFittingCharge rows p o : ℚ)) ≤ (retention * M : ℕ)
  rw [Finset.expect_singleton]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg retention)) _).trans debit

end OnlineReachabilityPreservers
