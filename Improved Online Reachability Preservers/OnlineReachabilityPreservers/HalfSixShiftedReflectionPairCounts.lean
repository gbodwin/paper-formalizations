import OnlineReachabilityPreservers.HalfSixShiftedReflectionForestOffsets

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

private theorem shifted_same_blocks_iff_add_unwrapped {L a b offset : ℕ} (positive : 0 < L) :
    (a + offset % L) / L = (b + offset % L) / L ↔
      (a + offset) / L = (b + offset) / L := by
  have unwrap (x : ℕ) : x + offset = x + offset % L + L * (offset / L) := by
    have split := Nat.mod_add_div offset L
    omega
  rw [unwrap a, unwrap b]
  rw [Nat.add_mul_div_left _ _ positive, Nat.add_mul_div_left _ _ positive]
  omega

/-- Reflecting the ranks of a comparison with a negative phase
turns it into a comparison with a positive phase. -/
theorem reflected_shifted_same_blocks_iff {L c d : ℕ} (positive : 0 < L)
    (ordered : c ≤ d) (s : Fin L) :
    let first := L - 1 - d % L
    ((first + s.val) / L = (first + (d - c) + s.val) / L) ↔
      (c + (L - s.val)) / L = (d + (L - s.val)) / L := by
  let first := L - 1 - d % L
  have phase := s.isLt
  have bound := Nat.mod_lt d positive
  have sums : first + s.val + (d + (L - s.val)) =
      first + (d - c) + s.val + (c + (L - s.val)) := by omega
  have aligned : (first + s.val + (d + (L - s.val))) % L = L - 1 := by
    rw [show first + s.val + (d + (L - s.val)) = d + first + L by omega, Nat.add_mod_right]
    rw [← Nat.mod_add_mod d L first]
    have heads : d % L + first = L - 1 := by dsimp [first]; omega
    rw [heads, Nat.mod_eq_of_lt (show L - 1 < L by omega)]
  exact shiftedQuotients_eq_iff_of_reflected_ranks positive sums aligned

/-- Choose positive-phase endpoints for either choice of row sign. -/
def signedComparisonPositiveRanks {L : ℕ} (origin : Fin L) (sign : Bool) (a b : ℕ) : ℕ × ℕ :=
  if sign then (a + origin.val, b + origin.val)
  else
    let first := L - 1 - (b + origin.val) % L
    (first, first + (b - a))

theorem signedComparisonPositiveRanks_ordered {L a b : ℕ} (origin : Fin L) (sign : Bool)
    (ordered : a ≤ b) :
    (signedComparisonPositiveRanks origin sign a b).1 ≤ (signedComparisonPositiveRanks origin sign a b).2 := by
  cases sign
  · simp [signedComparisonPositiveRanks]
  · simpa [signedComparisonPositiveRanks] using Nat.add_le_add_right ordered origin.val

/-- A comparison at a signed phase crosses exactly when its
positive-phase representative crosses. -/
theorem signedComparison_same_blocks_iff_positiveRanks {r L a b : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (i : Fin r) (ordered : a ≤ b) :
    let f := shiftedSignedCommonHalfSixPhase origin sign s i
    let ranks := signedComparisonPositiveRanks (origin i) (sign i) a b
    (a + f.val) / L = (b + f.val) / L ↔ (ranks.1 + s.val) / L = (ranks.2 + s.val) / L := by
  have positive := Nat.zero_lt_of_lt s.isLt
  cases direction : sign i
  · simp only [signedComparisonPositiveRanks, shiftedSignedCommonHalfSixPhase, direction,
      Bool.false_eq_true, ite_false]
    rw [shifted_same_blocks_iff_add_unwrapped positive]
    have reflected := reflected_shifted_same_blocks_iff positive
      (Nat.add_le_add_right ordered (origin i).val) s
    rw [Nat.add_sub_add_right, Nat.add_assoc a, Nat.add_assoc b] at reflected
    exact reflected.symm
  · simp only [signedComparisonPositiveRanks, shiftedSignedCommonHalfSixPhase, direction, ite_true]
    rw [shifted_same_blocks_iff_add_unwrapped positive]
    simp only [Nat.add_assoc]

/-- The exact number of signed phases cutting the first comparison
but preserving the reverse is the common-phase count of their
positive-phase representatives. -/
theorem signedOppositeCrossing_count {r L a b c d : ℕ} (origin : Fin r → Fin L)
    (sign : Fin r → Bool) (i j : Fin r) (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d) :
    let f := signedComparisonPositiveRanks (origin i) (sign i) a b
    let g := signedComparisonPositiveRanks (origin j) (sign j) c d
    (univ.filter fun s : Fin L =>
      let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (a + (phase i).val) / L ≠ (b + (phase i).val) / L ∧
      (c + (phase j).val) / L = (d + (phase j).val) / L).card =
        commonPhaseCrossingOnlyCount L f.1 f.2 g.1 g.2 := by
  dsimp only
  rw [← phasedComparison_crossing_only_count positive
    (signedComparisonPositiveRanks_ordered (origin i) (sign i) forward)
    (signedComparisonPositiveRanks_ordered (origin j) (sign j) reverse)]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr (not_congr (signedComparison_same_blocks_iff_positiveRanks origin sign s i forward))
    (signedComparison_same_blocks_iff_positiveRanks origin sign s j reverse)

/-- The one-way crossing count grows by at most the cyclic distance
between the starting residues, above the excess of forward span. -/
theorem commonPhaseCrossingOnlyCount_le_span_difference_add_cyclic_distance
    {L a b c d : ℕ} (positive : 0 < L) :
    let shift := (c % L + L - a % L) % L
    commonPhaseCrossingOnlyCount L a b c d ≤
      min L (b - a) - min L (d - c) + min shift (L - shift) := by
  let f := min L (b - a)
  let g := min L (d - c)
  let t := (c % L + L - a % L) % L
  have hf : f ≤ L := min_le_left _ _
  have hg : g ≤ L := min_le_left _ _
  have ht : t ≤ L := (Nat.mod_lt _ positive).le
  change ((L - g - t) - (L - f)) +
      (min L (L + (L - g) - t) - max (L - f) (L - t)) ≤
    f - g + min t (L - t)
  omega



theorem signedComparisonPositiveRanks_span {L a b : ℕ} (origin : Fin L) (sign : Bool) :
    (signedComparisonPositiveRanks origin sign a b).2 - (signedComparisonPositiveRanks origin sign a b).1 =
      b - a := by
  cases sign <;> simp [signedComparisonPositiveRanks, Nat.add_sub_add_right]

/-- The common-phase estimate controls signed phases by rank spans
and cyclic distance of the transformed starting residues. -/
theorem signedOppositeCrossing_count_le_span_difference_add_cyclic_distance
    {r L a b c d : ℕ} (origin : Fin r → Fin L) (sign : Fin r → Bool) (i j : Fin r)
    (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d) :
    let f := signedComparisonPositiveRanks (origin i) (sign i) a b
    let g := signedComparisonPositiveRanks (origin j) (sign j) c d
    let t := (g.1 % L + L - f.1 % L) % L
    (univ.filter fun s : Fin L =>
      let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (a + (phase i).val) / L ≠ (b + (phase i).val) / L ∧
      (c + (phase j).val) / L = (d + (phase j).val) / L).card ≤
        min L (b - a) - min L (d - c) + min t (L - t) := by
  let f := signedComparisonPositiveRanks (origin i) (sign i) a b
  let g := signedComparisonPositiveRanks (origin j) (sign j) c d
  have bound := commonPhaseCrossingOnlyCount_le_span_difference_add_cyclic_distance
    (L := L) (a := f.1) (b := f.2) (c := g.1) (d := g.2) positive
  change _ ≤ min L (b - a) - min L (d - c) +
    min ((g.1 % L + L - f.1 % L) % L) (L - (g.1 % L + L - f.1 % L) % L)
  rw [signedOppositeCrossing_count origin sign i j positive forward reverse]
  simpa only [f, g, signedComparisonPositiveRanks_span] using bound

private noncomputable def signedOppositeCases {n r : ℕ} (rows : Fin r → List (Fin n)) :
    Finset (Fin r × Fin r × Fin n × Fin n) :=
  univ.filter fun ⟨i, j, x, y⟩ => i ≠ j ∧ Before rows i x y ∧ Before rows j y x

private def activeOppositeCase {n r L : ℕ} (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L)
    (pair : Fin r × Fin r × Fin n × Fin n) : Prop :=
  let ⟨i, j, x, y⟩ := pair
  let rank k v := (rows k).idxOf v + (offset k).val
  (rank i x) / L ≠ (rank i y) / L ∧ (rank j y) / L = (rank j x) / L

/-- Charge each active opposite case once over the signed cycle. -/
noncomputable def halfSixSignedOppositePairDebit {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) : ℕ :=
  ∑ pair ∈ signedOppositeCases rows,
    let ⟨i, j, x, y⟩ := pair
    let f := signedComparisonPositiveRanks (origin i) (sign i) ((rows i).idxOf x) ((rows i).idxOf y)
    let g := signedComparisonPositiveRanks (origin j) (sign j) ((rows j).idxOf y) ((rows j).idxOf x)
    commonPhaseCrossingOnlyCount L f.1 f.2 g.1 g.2


private noncomputable def signedLongCornerCases {n r : ℕ} (rows : Fin r → List (Fin n))
    (span : ℕ) : Finset (Fin r × Fin n × Fin n) :=
  univ.filter fun ⟨i, x, y⟩ => ThreeBridgeCornerPairOn rows i x y ∧
    span < (rows i).idxOf y - (rows i).idxOf x

private def signedCornerCrosses {n r L : ℕ} (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L)
    (corner : Fin r × Fin n × Fin n) : Prop :=
  let ⟨i, x, y⟩ := corner
  ((rows i).idxOf x + (offset i).val) / L ≠ ((rows i).idxOf y + (offset i).val) / L

/-- Long protected corners are charged their clipped spans. -/
noncomputable def halfSixSignedLongCornerDebit {n r : ℕ} (rows : Fin r → List (Fin n)) (L span : ℕ) : ℕ :=
  ∑ pair ∈ signedLongCornerCases rows span, min L ((rows pair.1).idxOf pair.2.2 - (rows pair.1).idxOf pair.2.1)

/-- Mark the boundary band and the first incidence of each long
crossed corner or active opposite pair. -/
noncomputable def halfSixBoundaryRepairMask {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) (span : ℕ) : Finset (Fin r × Fin n) :=
  halfSixShiftedBoundarySeed rows offset span ∪
    (((signedLongCornerCases rows span).filter (signedCornerCrosses rows offset)).image
      (fun ⟨i, x, _⟩ => (i, x)) ∪
    ((signedOppositeCases rows).filter (activeOppositeCase rows offset)).image
      (fun ⟨i, _, x, _⟩ => (i, x)))

theorem halfSixBoundaryRepairMask_is_cover {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) (positive : 0 < L) (span : ℕ) :
    HalfSixJointPhaseCover rows offset (halfSixBoundaryRepairMask rows offset span) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cell on
    rcases mem_union.mp on with seed | remaining
    · exact filter_subset _ _ seed
    · rcases mem_union.mp remaining with corner | opposite
      · obtain ⟨⟨i, x, y⟩, live, rfl⟩ := mem_image.mp corner
        have role : ThreeBridgeCornerPairOn rows i x y := (mem_filter.mp (mem_filter.mp live).1).2.1
        exact mem_pieceIncidences.mpr ⟨mem_univ _, role.before.1⟩
      · obtain ⟨⟨i, j, x, y⟩, live, rfl⟩ := mem_image.mp opposite
        have forward : Before rows i x y := (mem_filter.mp (mem_filter.mp live).1).2.2.1
        exact mem_pieceIncidences.mpr ⟨mem_univ _, forward.1⟩
  · intro i j x y different forward reverse cross survives
    refine Or.inl (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(i, j, x, y), ?_, rfl⟩)))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, different, forward, reverse⟩, cross, survives⟩
  · intro i x y role cross
    rcases le_or_gt ((rows i).idxOf y - (rows i).idxOf x) span with short | long
    · exact Or.inr (mem_union_left _ (mem_halfSixShiftedBoundarySeed_of_short_crossing
        rows offset span positive role.before cross short))
    · refine Or.inl (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(i, x, y), ?_, rfl⟩)))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, role, long⟩, cross⟩

private theorem signedCorner_crossing_count {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    (i : Fin r) (x y : Fin n) (order : (rows i).idxOf x ≤ (rows i).idxOf y) :
    (univ.filter fun s : Fin L =>
      signedCornerCrosses rows (shiftedSignedCommonHalfSixPhase origin sign s) (i, x, y)).card =
        min L ((rows i).idxOf y - (rows i).idxOf x) := by
  let a := (rows i).idxOf x
  let b := (rows i).idxOf y
  let ranks := signedComparisonPositiveRanks (origin i) (sign i) a b
  have count := phasedComparison_crossing_count positive
    (signedComparisonPositiveRanks_ordered (origin i) (sign i) order)
  rw [signedComparisonPositiveRanks_span] at count
  have equal :
      (univ.filter fun s : Fin L =>
        signedCornerCrosses rows (shiftedSignedCommonHalfSixPhase origin sign s) (i, x, y)) =
      univ.filter (fun s : Fin L => (ranks.1 + s.val) / L ≠ (ranks.2 + s.val) / L) := by
    ext s
    have point := not_congr (signedComparison_same_blocks_iff_positiveRanks origin sign s i order)
    exact ⟨fun on => mem_filter.mpr ⟨mem_univ _, point.mp (mem_filter.mp on).2⟩,
      fun on => mem_filter.mpr ⟨mem_univ _, point.mpr (mem_filter.mp on).2⟩⟩
  exact (congrArg Finset.card equal).trans count

private theorem sum_case_card_by_phase {C S : Type*} [Fintype S] (cases : Finset C) (active : C → S → Prop) :
    (∑ s : S, (cases.filter fun pair => active pair s).card) =
      ∑ pair ∈ cases, (univ.filter fun s : S => active pair s).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Across all signed phases, the band count and active case counts
bound the total number of erased incidences. -/
theorem sum_halfSixBoundaryRepairMask_card_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L) (span : ℕ) :
    (∑ s : Fin L, (halfSixBoundaryRepairMask rows (shiftedSignedCommonHalfSixPhase origin sign s) span).card) ≤
      (∑ s : Fin L, (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card) +
        halfSixSignedLongCornerDebit rows L span + halfSixSignedOppositePairDebit rows origin sign := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let countOpposite s := ((signedOppositeCases rows).filter (activeOppositeCase rows (phase s))).card
  let countCorner s := ((signedLongCornerCases rows span).filter (signedCornerCrosses rows (phase s))).card
  have oppositeCounts : (∑ s : Fin L, countOpposite s) = halfSixSignedOppositePairDebit rows origin sign := by
    rw [sum_case_card_by_phase (signedOppositeCases rows) (fun pair s => activeOppositeCase rows (phase s) pair)]
    unfold halfSixSignedOppositePairDebit
    apply sum_congr rfl
    rintro ⟨i, j, x, y⟩ on
    obtain ⟨_, forward, reverse⟩ := (mem_filter.mp on).2
    let crossing (s : Fin L) :=
      ((rows i).idxOf x + (phase s i).val) / L ≠ ((rows i).idxOf y + (phase s i).val) / L ∧
        ((rows j).idxOf y + (phase s j).val) / L = ((rows j).idxOf x + (phase s j).val) / L
    have equal :
        (univ.filter fun s : Fin L => activeOppositeCase rows (phase s) (i, j, x, y)) =
          univ.filter crossing := by
      ext s
      exact ⟨fun on => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp on).2⟩,
        fun on => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp on).2⟩⟩
    have held := signedOppositeCrossing_count origin sign i j positive forward.2.2.le reverse.2.2.le
    calc
      _ = (univ.filter crossing).card := congrArg Finset.card equal
      _ = _ := by convert held using 1
  have cornerCounts : (∑ s : Fin L, countCorner s) = halfSixSignedLongCornerDebit rows L span := by
    rw [sum_case_card_by_phase (signedLongCornerCases rows span) (fun pair s => signedCornerCrosses rows (phase s) pair)]
    unfold halfSixSignedLongCornerDebit
    apply sum_congr rfl
    rintro ⟨i, x, y⟩ on
    have role : ThreeBridgeCornerPairOn rows i x y := (mem_filter.mp on).2.1
    exact signedCorner_crossing_count rows origin sign positive i x y role.before.2.2.le
  have perPhase (s : Fin L) : (halfSixBoundaryRepairMask rows (phase s) span).card ≤
      (halfSixShiftedBoundarySeed rows (phase s) span).card + countCorner s + countOpposite s := by
    let corners := ((signedLongCornerCases rows span).filter (signedCornerCrosses rows (phase s))).image
      (fun ⟨i, x, _⟩ => (i, x))
    let opposites := ((signedOppositeCases rows).filter (activeOppositeCase rows (phase s))).image
      (fun ⟨i, _, x, _⟩ => (i, x))
    have extra : (corners ∪ opposites).card ≤ countCorner s + countOpposite s :=
      (card_union_le corners opposites).trans (Nat.add_le_add card_image_le card_image_le)
    change (halfSixShiftedBoundarySeed rows (phase s) span ∪ (corners ∪ opposites)).card ≤ _
    exact (card_union_le _ _).trans ((Nat.add_le_add_left extra _).trans (by rw [Nat.add_assoc]))
  calc
    _ ≤ ∑ s : Fin L, ((halfSixShiftedBoundarySeed rows (phase s) span).card + countCorner s + countOpposite s) :=
      sum_le_sum fun s _ => perPhase s
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, cornerCounts, oppositeCounts,
      sum_halfSixSignedBoundarySeed_card_eq_common]

/-- An exact band count and signed comparison costs give an
output-average half-six cleaning criterion. -/
theorem regularization_list_output_average_half_six_of_signed_phase_repair_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := (∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
        halfSixSignedLongCornerDebit rows L span + halfSixSignedOppositePairDebit rows origin sign
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let masks s := halfSixBoundaryRepairMask rows (phase s) span
  refine regularization_list_output_average_half_six_of_shifted_cover_sum rows simple half positive
    phase masks _ (fun s => halfSixBoundaryRepairMask_is_cover rows (phase s) positive span)
    ?_ rowSupport mass degree debit
  have counted := sum_halfSixBoundaryRepairMask_card_le rows origin sign positive span
  rw [sum_halfSixShiftedBoundarySeed_card_eq_row_lengths rows simple origin positive span] at counted
  exact counted

end OnlineReachabilityPreservers
