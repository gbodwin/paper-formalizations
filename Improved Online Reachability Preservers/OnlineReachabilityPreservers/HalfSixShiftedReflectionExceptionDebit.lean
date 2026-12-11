import OnlineReachabilityPreservers.HalfSixShiftedReflectionBoundaryError

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- An aligned boundary rank exists precisely when the last boundary
rank at or before the allowed start bound also meets the end bound. -/
theorem exists_aligned_reflectionRank_iff {L start finish T : ℕ} (positive : 0 < L) :
    (∃ h : ℕ, h % L = L - 1 ∧ h ≤ start + T ∧ finish ≤ h + T) ↔
      let q := (start + T + 1) / L
      0 < q ∧ finish ≤ L * q - 1 + T := by
  let q := (start + T + 1) / L
  have qBound : (start + T + 1) % L + L * q = start + T + 1 :=
    Nat.mod_add_div (start + T + 1) L
  change (∃ h : ℕ, h % L = L - 1 ∧ h ≤ start + T ∧ finish ≤ h + T) ↔
    0 < q ∧ finish ≤ L * q - 1 + T
  constructor
  · rintro ⟨h, aligned, before, after⟩
    have decomposition := Nat.mod_add_div h L
    rw [aligned] at decomposition
    have boundary : h + 1 = L * (h / L + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have fits : h / L + 1 ≤ q := by
      apply (Nat.le_div_iff_mul_le positive).mpr
      rw [Nat.mul_comm, ← boundary]
      omega
    have beforeLast := Nat.mul_le_mul_left L fits
    rw [← boundary] at beforeLast
    exact ⟨(Nat.succ_pos _).trans_le fits, by omega⟩
  · rintro ⟨nonzero, after⟩
    let h := L * q - 1
    have fits : L ≤ L * q := by
      simpa using Nat.mul_le_mul_left L nonzero
    refine ⟨h, ?_, ?_, after⟩
    · have shape : h = L * (q - 1) + (L - 1) := by
        have split : L * q = L * (q - 1) + L := by
          calc
            _ = L * ((q - 1) + 1) := congrArg (L * ·) (Nat.sub_add_cancel nonzero).symm
            _ = _ := by rw [Nat.mul_add, Nat.mul_one]
        dsimp only [h]
        omega
      rw [shape, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show L - 1 < L by omega)]
    · dsimp only [h]
      omega


/-- The exact test for an aligned rank satisfying both error bounds
and for opposite signs on this comparison. -/
def halfSixOppositeCaseFitsBand {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T : ℕ)
    (pair : Fin r × Fin r × Fin n × Fin n) : Prop :=
  let ⟨i, j, x, y⟩ := pair
  let start := (rows i).idxOf x + (origin i).val + ((rows j).idxOf x + (origin j).val)
  let finish := (rows i).idxOf y + (origin i).val + ((rows j).idxOf y + (origin j).val)
  let q := (start + T + 1) / L
  sign i ≠ sign j ∧ 0 < q ∧ finish ≤ L * q - 1 + T

noncomputable def halfSixOppositeCasesOutside {n r : ℕ} (rows : Fin r → List (Fin n))
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) :
    Finset (Fin r × Fin r × Fin n × Fin n) :=
  (halfSixSignedOppositeCases rows).filter fun pair => ¬ covered pair

noncomputable def halfSixSourceRowsForBand {n r : ℕ} (rows : Fin r → List (Fin n))
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) : Finset (Fin r) :=
  ((halfSixSignedOppositeCases rows).filter (covered)).image Prod.fst

noncomputable def halfSixRowsForBand {n r : ℕ} (rows : Fin r → List (Fin n))
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) (i : Fin r) : List (Fin n) :=
  if i ∈ halfSixSourceRowsForBand rows covered then rows i else []

/-- Mark the two-sided boundary band using the tolerance of the
row containing each incidence. -/
noncomputable def halfSixRowwiseTwoSidedBoundaryBand {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) (tolerance : Fin r → ℕ) : Finset (Fin r × Fin n) :=
  (pieceIncidences rows univ).filter fun cell =>
    let residue := ((rows cell.1).idxOf cell.2 + (offset cell.1).val) % L
    residue < tolerance cell.1 ∨ L - residue ≤ tolerance cell.1

/-- At a saturated tolerance the boundary band marks every
occupied incidence on that row, regardless of its offset. -/
theorem mem_halfSixRowwiseTwoSidedBoundaryBand_of_saturated {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) (tolerance : Fin r → ℕ)
    (cell : Fin r × Fin n) (saturated : L ≤ 2 * tolerance cell.1) :
    cell ∈ halfSixRowwiseTwoSidedBoundaryBand rows offset tolerance ↔
      cell ∈ pieceIncidences rows univ := by
  unfold halfSixRowwiseTwoSidedBoundaryBand
  rw [mem_filter]
  apply and_iff_left_of_imp
  intro _
  dsimp only
  omega

/-- Across all signed phases, row i contributes its length times
the number of marked residues at that row's tolerance. -/
theorem sum_halfSixRowwiseTwoSidedBoundaryBand_card {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (positive : 0 < L) (tolerance : Fin r → ℕ) :
    (∑ s : Fin L, (halfSixRowwiseTwoSidedBoundaryBand rows
      (shiftedSignedCommonHalfSixPhase origin sign s) tolerance).card) =
      ∑ i, min L (2 * tolerance i) * (rows i).length := by
  let occupied := pieceIncidences rows univ
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let marked (s : Fin L) (cell : Fin r × Fin n) :=
    cell ∈ halfSixRowwiseTwoSidedBoundaryBand rows (phase s) tolerance
  let charge (i : Fin r) := min L (2 * tolerance i)
  have filterEq (s : Fin L) : occupied.filter (marked s) = halfSixRowwiseTwoSidedBoundaryBand rows
      (phase s) tolerance := by
    ext cell
    simp only [mem_filter, marked]
    exact and_iff_right_of_imp (fun on => filter_subset _ _ on)
  calc
    _ = ∑ s : Fin L, (occupied.filter (marked s)).card :=
      sum_congr rfl fun s _ => (congrArg Finset.card (filterEq s)).symm
    _ = ∑ cell ∈ occupied, (univ.filter fun s : Fin L => marked s cell).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = ∑ cell ∈ occupied, charge cell.1 := by
      apply sum_congr rfl
      intro cell on
      have same : (univ.filter fun s : Fin L => marked s cell) =
          univ.filter (fun s : Fin L => cell ∈ halfSixTwoSidedBoundaryBand rows (phase s) (tolerance cell.1)) := by
        ext s
        simp only [mem_filter, marked, halfSixRowwiseTwoSidedBoundaryBand, halfSixTwoSidedBoundaryBand]
      rw [same]
      exact card_halfSixSignedTwoSidedBoundaryPhases rows origin sign positive (tolerance cell.1) on
    _ = ∑ a ∈ (univ : Finset (Fin r)).product (univ : Finset (Fin n)),
        if a.2 ∈ rows a.1 then charge a.1 else 0 := by
      change (∑ cell ∈ pieceIncidences rows univ, charge cell.1) = _
      rw [pieceIncidences, sum_filter]
    _ = ∑ i : Fin r, ∑ x : Fin n, if x ∈ rows i then charge i else 0 :=
      sum_product' _ _ (fun i x => if x ∈ rows i then charge i else 0)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have selected : (univ.filter fun x => x ∈ rows i) = (rows i).toFinset := by ext x; simp
      rw [← sum_filter, selected, sum_const, List.toFinset_card_of_nodup (simple i), Nat.nsmul_eq_mul,
        Nat.mul_comm]

/-- A comparison fits if the reflected error test succeeds at
its source tolerance or the band covers that entire row. -/
def halfSixOppositeCaseFitsRowwiseBand {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (tolerance : Fin r → ℕ)
    (pair : Fin r × Fin r × Fin n × Fin n) : Prop :=
  halfSixOppositeCaseFitsBand rows origin sign (tolerance pair.1) pair ∨ L ≤ 2 * tolerance pair.1

/-- Use the two-sided band on source rows of the chosen comparisons.
Mark exceptional opposite cases individually. -/
noncomputable def halfSixRowwiseBandRepairMask {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (tolerance : Fin r → ℕ) (span : ℕ)
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) :
    Finset (Fin r × Fin n) :=
  let phase := shiftedSignedCommonHalfSixPhase origin sign s
  halfSixCornerRepairMask rows phase span ∪
    (halfSixRowwiseTwoSidedBoundaryBand (halfSixRowsForBand rows covered) phase tolerance ∪
      halfSixOppositeRepairMaskOn rows phase (halfSixOppositeCasesOutside rows covered))

theorem halfSixRowwiseBandRepairMask_is_cover {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (tolerance : Fin r → ℕ) (span : ℕ)
    (covered : Fin r × Fin r × Fin n × Fin n → Prop)
    (fit : ∀ pair ∈ halfSixSignedOppositeCases rows, covered pair →
      halfSixOppositeCaseFitsRowwiseBand rows origin sign tolerance pair) :
    HalfSixJointPhaseCover rows (shiftedSignedCommonHalfSixPhase origin sign s)
      (halfSixRowwiseBandRepairMask rows origin sign s tolerance span covered) := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign s
  let restricted := halfSixRowsForBand rows covered
  let chosen := halfSixSourceRowsForBand rows covered
  let exceptional := halfSixOppositeCasesOutside rows covered
  have positive := Nat.zero_lt_of_lt s.isLt
  have retained (i : Fin r) (on : i ∈ chosen) : restricted i = rows i := by
    exact ite_eq_left on
  have bandSupport : halfSixRowwiseTwoSidedBoundaryBand restricted phase tolerance ⊆ pieceIncidences rows univ := by
    intro cell on
    obtain ⟨inRows, _⟩ := mem_filter.mp on
    obtain ⟨_, present⟩ := mem_pieceIncidences.mp inRows
    have within : cell.2 ∈ rows cell.1 := by
      by_cases selected : cell.1 ∈ chosen
      · simpa only [retained cell.1 selected] using present
      · have empty : restricted cell.1 = [] := ite_eq_right selected
        rw [empty] at present
        exact (List.not_mem_nil present).elim
    exact mem_pieceIncidences.mpr ⟨mem_univ _, within⟩
  refine ⟨union_subset (halfSixCornerRepairMask_supported rows phase span)
    (union_subset bandSupport (halfSixOppositeRepairMaskOn_supported rows phase (filter_subset _ _))), ?_, ?_⟩
  · intro i j x y apart forward reverse cross survives
    have raw : (i, j, x, y) ∈ halfSixSignedOppositeCases rows :=
      mem_filter.mpr ⟨mem_univ _, apart, forward, reverse⟩
    by_cases selected : covered (i, j, x, y)
    · have source : i ∈ chosen := mem_image.mpr ⟨(i, j, x, y), mem_filter.mpr ⟨raw, selected⟩, rfl⟩
      have asBand (v : Fin n) (present : v ∈ rows i)
          (near : ((rows i).idxOf v + (phase i).val) % L < tolerance i ∨
            L - ((rows i).idxOf v + (phase i).val) % L ≤ tolerance i) :
          (i, v) ∈ halfSixRowwiseTwoSidedBoundaryBand restricted phase tolerance := by
        apply mem_filter.mpr
        rw [mem_pieceIncidences]
        simpa only [retained i source] using And.intro (And.intro (mem_univ i) present) near
      rcases fit _ raw selected with fitted | saturated
      · obtain ⟨different, boundary⟩ := fitted
        obtain ⟨h, aligned, left, right⟩ := (exists_aligned_reflectionRank_iff positive).mpr boundary
        have nearby := signed_crossing_only_implies_reflected_boundary_error origin sign s i j different
          forward.2.2.le reverse.2.2.le aligned left right cross survives
        rcases nearby with nearStart | nearFinish
        · exact Or.inl (mem_union_right _ (mem_union_left _ (asBand x forward.1 (Or.inr nearStart))))
        · exact Or.inr (Or.inl (mem_union_right _ (mem_union_left _
            (asBand y forward.2.1 (Or.inl nearFinish)))))
      · have marked := (mem_halfSixRowwiseTwoSidedBoundaryBand_of_saturated restricted phase
            tolerance (i, x) saturated).mpr (mem_pieceIncidences.mpr
              ⟨mem_univ _, by simpa only [retained i source] using forward.1⟩)
        exact Or.inl (mem_union_right _ (mem_union_left _ marked))
    · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(i, j, x, y),
        mem_filter.mpr ⟨mem_filter.mpr ⟨raw, selected⟩, cross, survives⟩, rfl⟩)))
  · intro i x y role cross
    exact (halfSixCornerRepairMask_hits rows phase positive span role cross).imp
      (mem_union_left _) (mem_union_left _)


/-- The cost combines the ordinary corner band, long-corner cases,
the two-sided band on selected source rows, and exceptional pairs. -/
noncomputable def halfSixRowwiseBandRepairDebit {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (tolerance : Fin r → ℕ) (span : ℕ)
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) : ℕ :=
  (∑ i, let clipped := min (min L span) (rows i).length
    clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
    halfSixSignedLongCornerDebit rows L span +
    (∑ i, min L (2 * tolerance i) * (halfSixRowsForBand rows covered i).length) +
    halfSixSignedOppositePairDebitOn rows origin sign (halfSixOppositeCasesOutside rows covered)

theorem sum_halfSixRowwiseBandRepairMask_card_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    (tolerance : Fin r → ℕ) (span : ℕ)
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) :
    (∑ s : Fin L, (halfSixRowwiseBandRepairMask rows origin sign s tolerance span covered).card) ≤
      halfSixRowwiseBandRepairDebit rows origin sign tolerance span covered := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let restricted := halfSixRowsForBand rows covered
  let exceptional := halfSixOppositeCasesOutside rows covered
  have sparseSimple (i : Fin r) : (restricted i).Nodup := by
    by_cases kept : i ∈ halfSixSourceRowsForBand rows covered
    · simpa only [restricted, halfSixRowsForBand, ite_eq_left kept] using simple i
    · simp only [restricted, halfSixRowsForBand, ite_eq_right kept, List.nodup_nil]
  have corners := sum_halfSixCornerRepairMask_card_le rows origin sign positive span
  rw [sum_halfSixShiftedBoundarySeed_card_eq_row_lengths rows simple origin positive span] at corners
  have band := sum_halfSixRowwiseTwoSidedBoundaryBand_card restricted sparseSimple origin sign positive tolerance
  have opposites := sum_halfSixOppositeRepairMaskOn_card_le rows origin sign positive
    (cases := exceptional) (filter_subset _ _)
  calc
    _ ≤ ∑ s : Fin L, ((halfSixCornerRepairMask rows (phase s) span).card +
        (halfSixRowwiseTwoSidedBoundaryBand restricted (phase s) tolerance).card +
        (halfSixOppositeRepairMaskOn rows (phase s) exceptional).card) := by
      apply sum_le_sum
      intro s _
      let c := halfSixCornerRepairMask rows (phase s) span
      let b := halfSixRowwiseTwoSidedBoundaryBand restricted (phase s) tolerance
      let o := halfSixOppositeRepairMaskOn rows (phase s) exceptional
      change (c ∪ (b ∪ o)).card ≤ c.card + b.card + o.card
      exact ((card_union_le c (b ∪ o)).trans
        (Nat.add_le_add_left (card_union_le b o) c.card)).trans_eq (Nat.add_assoc _ _ _).symm
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, band]
      exact Nat.add_le_add (Nat.add_le_add_right corners _) opposites

/-- Mix a chosen two-sided band with exact charges for the remaining comparisons
to clean a simple half-six system under the sparse row and debit bounds. -/
theorem regularization_list_output_average_half_six_of_rowwise_band_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (tolerance : Fin r → ℕ) (span : ℕ)
    (covered : Fin r × Fin r × Fin n × Fin n → Prop)
    (fit : ∀ pair ∈ halfSixSignedOppositeCases rows, covered pair →
      halfSixOppositeCaseFitsRowwiseBand rows origin sign tolerance pair)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixRowwiseBandRepairDebit rows origin sign tolerance span covered
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_shifted_cover_sum rows simple half positive
    (shiftedSignedCommonHalfSixPhase origin sign) (fun s => halfSixRowwiseBandRepairMask rows origin sign s tolerance span covered) _
    (fun s => halfSixRowwiseBandRepairMask_is_cover rows origin sign s tolerance span covered fit)
    (sum_halfSixRowwiseBandRepairMask_card_le rows simple origin sign positive tolerance span covered) rowSupport mass degree debit


/-- Use the two-sided band on source rows of the chosen comparisons.
Mark exceptional opposite cases individually. -/
noncomputable def halfSixChosenBandRepairMask {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (T span : ℕ) (covered : Fin r × Fin r × Fin n × Fin n → Prop) :
    Finset (Fin r × Fin n) :=
  halfSixRowwiseBandRepairMask rows origin sign s (fun _ => T) span covered

theorem halfSixChosenBandRepairMask_is_cover {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (T span : ℕ) (covered : Fin r × Fin r × Fin n × Fin n → Prop)
    (fit : ∀ pair ∈ halfSixSignedOppositeCases rows, covered pair →
      halfSixOppositeCaseFitsBand rows origin sign T pair) :
    HalfSixJointPhaseCover rows (shiftedSignedCommonHalfSixPhase origin sign s)
      (halfSixChosenBandRepairMask rows origin sign s T span covered) :=
  halfSixRowwiseBandRepairMask_is_cover rows origin sign s (fun _ => T) span covered
    (fun pair hit chosen => Or.inl (fit pair hit chosen))

/-- The cost combines the ordinary corner band, long-corner cases,
the two-sided band on selected source rows, and exceptional pairs. -/
noncomputable def halfSixChosenBandRepairDebit {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ) (covered : Fin r × Fin r × Fin n × Fin n → Prop) : ℕ :=
  (∑ i, let clipped := min (min L span) (rows i).length
    clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
    halfSixSignedLongCornerDebit rows L span +
    min L (2 * T) * (∑ i, (halfSixRowsForBand rows covered i).length) +
    halfSixSignedOppositePairDebitOn rows origin sign (halfSixOppositeCasesOutside rows covered)

theorem sum_halfSixChosenBandRepairMask_card_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    (T span : ℕ) (covered : Fin r × Fin r × Fin n × Fin n → Prop) :
    (∑ s : Fin L, (halfSixChosenBandRepairMask rows origin sign s T span covered).card) ≤
      halfSixChosenBandRepairDebit rows origin sign T span covered :=
  by
  have bound := sum_halfSixRowwiseBandRepairMask_card_le rows simple origin sign positive
    (fun _ => T) span covered
  simpa only [halfSixChosenBandRepairMask, halfSixChosenBandRepairDebit, halfSixRowwiseBandRepairDebit,
    Finset.mul_sum] using bound

/-- Mix a chosen two-sided band with exact charges for the remaining comparisons
to clean a simple half-six system under the sparse row and debit bounds. -/
theorem regularization_list_output_average_half_six_of_chosen_band_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ) (covered : Fin r × Fin r × Fin n × Fin n → Prop)
    (fit : ∀ pair ∈ halfSixSignedOppositeCases rows, covered pair →
      halfSixOppositeCaseFitsBand rows origin sign T pair)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixChosenBandRepairDebit rows origin sign T span covered
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_shifted_cover_sum rows simple half positive
    (shiftedSignedCommonHalfSixPhase origin sign) (fun s => halfSixChosenBandRepairMask rows origin sign s T span covered) _
    (fun s => halfSixChosenBandRepairMask_is_cover rows origin sign s T span covered fit)
    (sum_halfSixChosenBandRepairMask_card_le rows simple origin sign positive T span covered) rowSupport mass degree debit


noncomputable def halfSixExceptionalOppositeCases {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T : ℕ) :
    Finset (Fin r × Fin r × Fin n × Fin n) :=
  halfSixOppositeCasesOutside rows (halfSixOppositeCaseFitsBand rows origin sign T)

noncomputable def halfSixBandSourceRows {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T : ℕ) : Finset (Fin r) :=
  halfSixSourceRowsForBand rows (halfSixOppositeCaseFitsBand rows origin sign T)

noncomputable def halfSixBandLimitedRows {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T : ℕ) (i : Fin r) : List (Fin n) :=
  halfSixRowsForBand rows (halfSixOppositeCaseFitsBand rows origin sign T) i

/-- Use the two-sided band only on rows where it covers a comparison.
Mark exceptional opposite cases individually. -/
noncomputable def halfSixExceptionalRepairMask {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (T span : ℕ) :
    Finset (Fin r × Fin n) :=
  halfSixChosenBandRepairMask rows origin sign s T span (halfSixOppositeCaseFitsBand rows origin sign T)

theorem halfSixExceptionalRepairMask_is_cover {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (T span : ℕ) :
    HalfSixJointPhaseCover rows (shiftedSignedCommonHalfSixPhase origin sign s)
      (halfSixExceptionalRepairMask rows origin sign s T span) :=
  halfSixChosenBandRepairMask_is_cover rows origin sign s T span (halfSixOppositeCaseFitsBand rows origin sign T) (fun _ _ hit => hit)

/-- The cost combines the ordinary corner band, long-corner cases,
the two-sided band on selected source rows, and exceptional pairs. -/
noncomputable def halfSixExceptionalRepairDebit {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ) : ℕ :=
  halfSixChosenBandRepairDebit rows origin sign T span (halfSixOppositeCaseFitsBand rows origin sign T)

theorem sum_halfSixExceptionalRepairMask_card_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    (T span : ℕ) :
    (∑ s : Fin L, (halfSixExceptionalRepairMask rows origin sign s T span).card) ≤
      halfSixExceptionalRepairDebit rows origin sign T span :=
  sum_halfSixChosenBandRepairMask_card_le rows simple origin sign positive T span (halfSixOppositeCaseFitsBand rows origin sign T)

/-- Turning off the two-sided band recovers a debit bounded by
counting every opposite comparison. -/
theorem halfSixExceptionalRepairDebit_zero_error_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ) :
    halfSixExceptionalRepairDebit rows origin sign 0 span ≤
      (∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
        halfSixSignedLongCornerDebit rows L span + halfSixSignedOppositePairDebit rows origin sign := by
  unfold halfSixExceptionalRepairDebit halfSixChosenBandRepairDebit
  simp only [Nat.mul_zero, min_eq_right (Nat.zero_le L), Nat.zero_mul, Nat.add_zero]
  apply Nat.add_le_add_left
  unfold halfSixSignedOppositePairDebit halfSixSignedOppositePairDebitOn halfSixOppositeCasesOutside
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- Mix a two-sided band with exact charges for exceptional comparisons
to clean a simple half-six system under the sparse row and debit bounds. -/
theorem regularization_list_output_average_half_six_of_exceptional_repair_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixExceptionalRepairDebit rows origin sign T span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_chosen_band_debit rows simple half positive
    origin sign T span (halfSixOppositeCaseFitsBand rows origin sign T) (fun _ _ hit => hit)
    rowSupport mass degree debit

theorem halfSixRowsForBand_length_le {n r : ℕ} (rows : Fin r → List (Fin n))
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) (i : Fin r) :
    (halfSixRowsForBand rows covered i).length ≤ (rows i).length := by
  unfold halfSixRowsForBand
  split <;> simp

end OnlineReachabilityPreservers
