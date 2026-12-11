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

/-- An upper bound on the average boundary debit combines with
the average adaptive fees and long packing allowance. -/
private theorem regularization_list_output_average_half_six_of_boundary_mean_and_long_packing
    {n p r L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (origin : Fin r → Fin L)
    (positive : 0 < L) (span : ℕ) (B : Fin L → ℕ)
    (fits : ∀ s : Fin L, (maskedShiftedHalfSixOccupied rows (L := L)
      (fun i => (shiftedCommonHalfSixPhase origin s i).val)
      (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span)).card ≤ p)
    (bound : ∀ s : Fin L, ∀ packing ⊆ halfSixLongShiftedConstraints rows
      (shiftedCommonHalfSixPhase origin s) span,
      (packing : Set (Finset (Fin r × Fin n))).PairwiseDisjoint id → packing.card ≤ B s)
    (meanBound : ℚ)
    (seedBound : (𝔼 s : Fin L,
      ((halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card : ℚ)) ≤ meanBound)
    (debit : let M := ∑ i, (rows i).length
      (M : ℚ) + (retention : ℚ) * (meanBound +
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
      meanBound + 𝔼 s : Fin L, (extra s : ℚ) := by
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
  refine regularization_list_output_average_half_six_of_boundary_mean_and_long_packing rows simple half origin positive span B fits bound _ ?_ debit
  rw [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, Fintype.card_fin]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast sum_halfSixShiftedBoundarySeed_card_le rows simple origin positive span)
    (Nat.cast_nonneg L)

/-- A rank shifted by less than one block is in a noninitial block
exactly when the new residue precedes the original rank. -/
theorem shiftedBlock_noninitial_iff_residue_lt_rank {L rank offset : ℕ} (offsetFit : offset < L) :
    0 < (rank + offset) / L ↔ (rank + offset) % L < rank := by
  have split := Nat.mod_add_div (rank + offset) L
  constructor
  · intro beyond
    have firstCut : L ≤ L * ((rank + offset) / L) := by
      simpa using Nat.mul_le_mul_left L beyond
    omega
  · intro smaller
    by_contra! initial
    rw [Nat.eq_zero_of_le_zero initial, Nat.mul_zero, Nat.add_zero] at split
    omega

/-- Over a full common phase cycle, a cell of rank k meets a band of
width span exactly min L (min span k) times. -/
theorem card_halfSixCommonBoundaryPhases_eq_rank {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (positive : 0 < L) (span : ℕ) {cell : Fin r × Fin n}
    (occupied : cell ∈ pieceIncidences rows univ) :
    (univ.filter fun s : Fin L =>
      cell ∈ halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card =
        min L (min span ((rows cell.1).idxOf cell.2)) := by
  let rank := (rows cell.1).idxOf cell.2
  let a := rank + (origin cell.1).val
  let band := range (min L (min span rank))
  have bandFit : ∀ k ∈ band, k < L := fun _ on => (mem_range.mp on).trans_le (min_le_left _ _)
  rw [← card_range (min L (min span rank)), ← card_common_phases_with_residue_in a positive band bandFit]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  let off := shiftedCommonHalfSixPhase origin s cell.1
  have residue :
      (rank + off.val) % L = (a + s.val) % L := by
    dsimp only [off, shiftedCommonHalfSixPhase]
    rw [Nat.add_mod_mod]
    congr 1
    dsimp only [a]
    ac_rfl
  change (cell ∈ (pieceIncidences rows univ).filter
      (fun _cell => 0 < ((rows _cell.1).idxOf _cell.2 +
        (shiftedCommonHalfSixPhase origin s _cell.1).val) / L ∧
        ((rows _cell.1).idxOf _cell.2 + (shiftedCommonHalfSixPhase origin s _cell.1).val) % L < span)) ↔
    (a + s.val) % L ∈ band
  rw [mem_filter, mem_range]
  change (cell ∈ pieceIncidences rows univ ∧ 0 < (rank + off.val) / L ∧ (rank + off.val) % L < span) ↔
    (a + s.val) % L < min L (min span rank)
  rw [and_iff_right occupied, shiftedBlock_noninitial_iff_residue_lt_rank off.isLt, residue]
  simp only [lt_min_iff, Nat.mod_lt _ positive, true_and, and_comm]

/-- Summing the exact number of marked phases at each rank gives
the total number of boundary erasures over a full common cycle. -/
theorem sum_halfSixShiftedBoundarySeed_card_eq_rank_sum {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (positive : 0 < L) (span : ℕ) :
    (∑ s : Fin L, (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card) =
      ∑ cell ∈ pieceIncidences rows univ, min L (min span ((rows cell.1).idxOf cell.2)) := by
  let active (s : Fin L) (cell : Fin r × Fin n) :=
    cell ∈ halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span
  have inside (s : Fin L) :
      (pieceIncidences rows univ).filter (active s) =
        halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span := by
    ext cell
    simp only [mem_filter, active]
    exact and_iff_right_of_imp (fun on => filter_subset _ _ on)
  calc
    _ = ∑ s : Fin L, ((pieceIncidences rows univ).filter (active s)).card := by simp only [inside]
    _ = ∑ cell ∈ pieceIncidences rows univ, (univ.filter fun s : Fin L => active s cell).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = _ := sum_congr rfl fun _ on => card_halfSixCommonBoundaryPhases_eq_rank rows origin positive span on

private theorem sum_clipped_rank_eq {V : Type*} [DecidableEq V] (row : List V)
    (simple : row.Nodup) (w : ℕ) :
    (∑ x ∈ row.toFinset, min w (row.idxOf x)) =
      ∑ k ∈ range row.length, min w k := by
  classical
  have fit (x : V) (on : x ∈ row.toFinset) : row.idxOf x < row.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp on)
  refine sum_bij' (fun x _ => row.idxOf x)
    (fun k on => row[k]'(mem_range.mp on)) ?_ ?_ ?_ ?_ ?_
  · exact fun x on => mem_range.mpr (fit x on)
  · exact fun k on => List.mem_toFinset.mpr (List.getElem_mem (mem_range.mp on))
  · exact fun x on => List.getElem_idxOf (fit x on)
  · exact fun k on => simple.idxOf_getElem k (mem_range.mp on)
  · intros
    rfl

private theorem sum_range_clipped_rank (w length : ℕ) :
    (∑ k ∈ range length, min w k) =
      let clipped := min w length
      clipped * (clipped - 1) / 2 + (length - clipped) * clipped := by
  have low {a : ℕ} (h : a ≤ w) :
      (∑ k ∈ range a, min w k) = a * (a - 1) / 2 := by
    rw [← sum_range_id]
    exact sum_congr rfl fun k on => min_eq_right ((mem_range.mp on).le.trans h)
  by_cases short : length ≤ w
  · simp [min_eq_right short, low short]
  · have wider : w ≤ length := Nat.le_of_lt (not_le.mp short)
    simp only [min_eq_left wider]
    conv_lhs => rw [← Nat.add_sub_of_le wider, sum_range_add, low le_rfl]
    congr 1
    calc
      _ = ∑ _ ∈ range (length - w), w := sum_congr rfl fun k _ => min_eq_left (Nat.le_add_right w k)
      _ = _ := by simp

/-- For simple rows the exact full-cycle erasure total depends only
on the row lengths and the smaller of the two widths. -/
theorem sum_halfSixShiftedBoundarySeed_card_eq_row_lengths {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L) (positive : 0 < L) (span : ℕ) :
    (∑ s : Fin L, (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card) =
      ∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped := by
  rw [sum_halfSixShiftedBoundarySeed_card_eq_rank_sum rows origin positive span]
  simp only [← min_assoc]
  let w := min L span
  let weight (i : Fin r) (x : Fin n) := min w ((rows i).idxOf x)
  calc
    _ = ∑ a ∈ (univ : Finset (Fin r)).product (univ : Finset (Fin n)),
        if a.2 ∈ rows a.1 then weight a.1 a.2 else 0 := by
      rw [pieceIncidences, sum_filter]
    _ = ∑ i : Fin r, ∑ x : Fin n, if x ∈ rows i then weight i x else 0 :=
      sum_product' _ _ (fun i x => if x ∈ rows i then weight i x else 0)
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      have selected : (univ.filter fun x => x ∈ rows i) = (rows i).toFinset := by ext x; simp
      rw [← sum_filter, selected]
      change (∑ x ∈ (rows i).toFinset, min w ((rows i).idxOf x)) = _
      rw [sum_clipped_rank_eq (rows i) (simple i), sum_range_clipped_rank]

/-- The exact boundary cost from the row lengths gives the mean debit in the
conditional output-average cleaning criterion. -/
theorem regularization_list_output_average_half_six_of_boundary_row_lengths_and_long_packing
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
      let E := ∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L +
        𝔼 s : Fin L, ((halfSixAdaptiveSurvivingCharge rows (shiftedCommonHalfSixPhase origin s)
          (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span) -
          (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card +
          4 * B s : ℕ) : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  refine regularization_list_output_average_half_six_of_boundary_mean_and_long_packing rows simple half origin positive span B fits bound _ ?_ debit
  rw [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, Fintype.card_fin,
    sum_halfSixShiftedBoundarySeed_card_eq_row_lengths rows simple origin positive span]

end OnlineReachabilityPreservers
