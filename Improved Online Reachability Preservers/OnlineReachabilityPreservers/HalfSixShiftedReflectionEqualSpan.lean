import OnlineReachabilityPreservers.HalfSixShiftedReflectionExceptionDebit

namespace OnlineReachabilityPreservers

/-- For equal clipped spans, the one-way crossing charge is exactly
the minimum of the crossing width, survival width and cyclic
separation of the starting residues. -/
theorem commonPhaseCrossingOnlyCount_eq_equal_clipped_spans
    {L a b c d : ℕ} (positive : 0 < L)
    (equal : min L (b - a) = min L (d - c)) :
    let f := min L (b - a)
    let shift := (c % L + L - a % L) % L
    commonPhaseCrossingOnlyCount L a b c d =
      min (min f (L - f)) (min shift (L - shift)) := by
  let f := min L (b - a)
  let g := min L (d - c)
  let shift := (c % L + L - a % L) % L
  have hf : f ≤ L := min_le_left _ _
  have hs : shift ≤ L := (Nat.mod_lt _ positive).le
  change f = g at equal
  change (L - g - shift - (L - f)) +
      (min L (L + (L - g) - shift) - max (L - f) (L - shift)) =
    min (min f (L - f)) (min shift (L - shift))
  rw [← equal]
  omega

/-- Equal clipped spans have the same one-way crossing charge in both
directions, regardless of the choice of starting residues. -/
theorem commonPhaseCrossingOnlyCount_comm_of_equal_clipped_spans
    {L a b c d : ℕ} (positive : 0 < L)
    (equal : min L (b - a) = min L (d - c)) :
    commonPhaseCrossingOnlyCount L a b c d = commonPhaseCrossingOnlyCount L c d a b := by
  rw [commonPhaseCrossingOnlyCount_eq_equal_clipped_spans positive equal,
    commonPhaseCrossingOnlyCount_eq_equal_clipped_spans positive equal.symm]
  rw [← equal]
  congr 1
  let x := a % L
  let y := c % L
  have hx : x < L := Nat.mod_lt _ positive
  have hy : y < L := Nat.mod_lt _ positive
  change min ((y + L - x) % L) (L - (y + L - x) % L) =
    min ((x + L - y) % L) (L - (x + L - y) % L)
  rcases lt_trichotomy x y with lower | same | higher
  · have forward : y + L - x = (y - x) + L := by omega
    have backward : x + L - y = L - (y - x) := by omega
    rw [forward, backward, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show y - x < L by omega),
      Nat.mod_eq_of_lt (show L - (y - x) < L by omega)]
    omega
  · rw [same]
  · have forward : y + L - x = L - (x - y) := by omega
    have backward : x + L - y = (x - y) + L := by omega
    rw [forward, backward, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show x - y < L by omega),
      Nat.mod_eq_of_lt (show L - (x - y) < L by omega)]
    omega

open Finset
open scoped BigOperators

/-- Group the charges of ordered rank pairs by their distance.
There are exactly m - gap pairs with any positive gap below m. -/
theorem sum_rank_pairs_by_gap (m : ℕ) (charge : ℕ → ℕ) :
    (∑ a ∈ ((range m).product (range m)).filter (fun p => p.1 < p.2),
      charge (a.2 - a.1)) =
      ∑ gap ∈ range m, if gap = 0 then 0 else (m - gap) * charge gap := by
  let pairs := ((range m).product (range m)).filter (fun p => p.1 < p.2)
  let distance (p : ℕ × ℕ) := p.2 - p.1
  have maps : ∀ a ∈ pairs, distance a ∈ range m := by
    rintro ⟨x, y⟩ on
    have yIn := (mem_product.mp (mem_filter.mp on).1).2
    exact mem_range.mpr ((Nat.sub_le y x).trans_lt (mem_range.mp yIn))
  change (∑ a ∈ pairs, charge (distance a)) = _
  rw [← sum_fiberwise_of_maps_to (g := distance) maps]
  apply sum_congr rfl
  intro gap _
  by_cases degenerate : gap = 0
  · rw [ite_eq_left degenerate]
    have empty : pairs.filter (fun a => distance a = gap) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x, y⟩ on
      obtain ⟨pair, difference⟩ := mem_filter.mp on
      have order := (mem_filter.mp pair).2
      change y - x = gap at difference
      omega
    rw [empty, sum_empty]
  · rw [ite_eq_right degenerate]
    let place (x : ℕ) := (x, x + gap)
    have fiber : pairs.filter (fun a => distance a = gap) = (range (m - gap)).image place := by
      ext a
      rcases a with ⟨x, y⟩
      constructor
      · intro inFiber
        obtain ⟨pair, difference⟩ := mem_filter.mp inFiber
        obtain ⟨within, order⟩ := mem_filter.mp pair
        obtain ⟨_, yBound⟩ := mem_product.mp within
        rw [mem_range] at yBound
        change y - x = gap at difference
        exact mem_image.mpr ⟨x, mem_range.mpr (by omega), Prod.ext rfl (by dsimp [place]; omega)⟩
      · intro found
        obtain ⟨z, small, eq⟩ := mem_image.mp found
        rw [← eq]
        rw [mem_range] at small
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr (by dsimp [place]; omega), mem_range.mpr (by dsimp [place]; omega)⟩,
          by dsimp [place]; omega⟩, by dsimp [distance, place]; omega⟩
    calc
      _ = ∑ _ ∈ pairs.filter (fun a => distance a = gap), charge gap := by
        apply sum_congr rfl
        intro a on
        rw [(mem_filter.mp on).2]
      _ = _ := by
        rw [sum_const, Nat.nsmul_eq_mul, fiber,
          card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq), card_range]

/-- For equal rank sums, once the upper end reaches the first boundary,
the exact tolerance test depends only on the shifted starting residue. -/
theorem exists_aligned_reflectionRank_equal_sums_iff {L rank T : ℕ}
    (positive : 0 < L) (reaches : L ≤ rank + T + 1) :
    (∃ h : ℕ, h % L = L - 1 ∧ h ≤ rank + T ∧ rank ≤ h + T) ↔
      (rank + T + 1) % L ≤ 2 * T := by
  let q := (rank + T + 1) / L
  have divides : 0 < q := Nat.div_pos reaches positive
  have fits : L ≤ L * q := by
    simpa using Nat.mul_le_mul_left L (show 1 ≤ q from divides)
  have split : (rank + T + 1) % L + L * q = rank + T + 1 :=
    Nat.mod_add_div _ _
  rw [exists_aligned_reflectionRank_iff positive]
  change (0 < q ∧ rank ≤ L * q - 1 + T) ↔ _
  rw [and_iff_right divides]
  omega

/-- An equal-sum opposite case fits its band precisely when its two signs
differ and the residue of the common sum is within the allowed window. -/
theorem halfSixOppositeCaseFitsBand_iff_of_equal_rank_sums {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (T : ℕ) (i j : Fin r) (x y : Fin n) (positive : 0 < L)
    (equal : (rows i).idxOf x + (rows j).idxOf x = (rows i).idxOf y + (rows j).idxOf y)
    (reaches : L ≤ (rows i).idxOf x + (rows j).idxOf x + (origin i).val + (origin j).val + T + 1) :
    halfSixOppositeCaseFitsBand rows origin sign T (i, j, x, y) ↔
      sign i ≠ sign j ∧
        ((rows i).idxOf x + (rows j).idxOf x + (origin i).val + (origin j).val + T + 1) % L ≤ 2 * T := by
  let rank := (rows i).idxOf x + (rows j).idxOf x + (origin i).val + (origin j).val
  change L ≤ rank + T + 1 at reaches
  have start : (rows i).idxOf x + (origin i).val + ((rows j).idxOf x + (origin j).val) = rank := by
    dsimp only [rank]
    omega
  have finish : (rows i).idxOf y + (origin i).val + ((rows j).idxOf y + (origin j).val) = rank := by
    dsimp only [rank]
    omega
  unfold halfSixOppositeCaseFitsBand
  dsimp only
  rw [start, finish]
  exact and_congr_right (fun _ => (exists_aligned_reflectionRank_iff positive).symm.trans
    (exists_aligned_reflectionRank_equal_sums_iff positive reaches))

private theorem reflected_start_separation {L a b : ℕ} (positive : 0 < L) :
    ((L - 1 - b % L) % L + L - a % L) % L = L - 1 - (a + b) % L := by
  let x := a % L
  let y := b % L
  have hx : x < L := Nat.mod_lt _ positive
  have hy : y < L := Nat.mod_lt _ positive
  rw [Nat.add_mod a b L]
  change ((L - 1 - y) % L + L - x) % L = L - 1 - (x + y) % L
  rw [Nat.mod_eq_of_lt (show L - 1 - y < L by omega)]
  by_cases small : x + y < L
  · have reduce : L - 1 - y + L - x = (L - 1 - (x + y)) + L := by omega
    rw [reduce, Nat.add_mod_right, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (show L - 1 - (x + y) < L by omega)]
  · have reduce : x + y = (x + y - L) + L := by omega
    conv_rhs => rw [reduce, Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt (show x + y - L < L by omega),
      Nat.mod_eq_of_lt (show L - 1 - y + L - x < L by omega)]
    omega

/-- On an equal-gap pair of reversed comparisons with opposite signs,
the exact charge depends only on the gap and the common reflected rank sum.
The first row here has positive sign. -/
theorem signedOppositeCrossing_count_of_equal_gap_of_pos_neg {r L a b c d : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i j : Fin r)
    (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d)
    (gap : b - a = d - c) (pos : sign i = true) (neg : sign j = false) :
    let width := min L (b - a)
    let residue := L - 1 - ((a + (origin i).val) + (d + (origin j).val)) % L
    (univ.filter fun s : Fin L =>
      let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (a + (phase i).val) / L ≠ (b + (phase i).val) / L ∧
      (c + (phase j).val) / L = (d + (phase j).val) / L).card =
      min (min width (L - width)) (min residue (L - residue)) := by
  rw [signedOppositeCrossing_count origin sign i j positive forward reverse]
  have equal : min L ((signedComparisonPositiveRanks (origin i) (sign i) a b).2 -
      (signedComparisonPositiveRanks (origin i) (sign i) a b).1) =
      min L ((signedComparisonPositiveRanks (origin j) (sign j) c d).2 -
      (signedComparisonPositiveRanks (origin j) (sign j) c d).1) := by
    simp only [signedComparisonPositiveRanks_span, gap]
  rw [commonPhaseCrossingOnlyCount_eq_equal_clipped_spans positive equal]
  simp only [signedComparisonPositiveRanks, pos, neg, Nat.add_sub_add_right,
    ite_true, Bool.false_eq_true, ite_false, reflected_start_separation positive]

/-- For equal-gap comparisons, switching the direction of the charge
does not change the number of phases charged. The signs and origins stay fixed. -/
theorem signedOppositeCrossing_count_comm_of_equal_gap {r L a b c d : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i j : Fin r)
    (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d) (gap : b - a = d - c) :
    (univ.filter fun s : Fin L =>
      let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (a + (phase i).val) / L ≠ (b + (phase i).val) / L ∧
      (c + (phase j).val) / L = (d + (phase j).val) / L).card =
    (univ.filter fun s : Fin L =>
      let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (c + (phase j).val) / L ≠ (d + (phase j).val) / L ∧
      (a + (phase i).val) / L = (b + (phase i).val) / L).card := by
  rw [signedOppositeCrossing_count origin sign i j positive forward reverse,
    signedOppositeCrossing_count origin sign j i positive reverse forward]
  apply commonPhaseCrossingOnlyCount_comm_of_equal_clipped_spans positive
  simp only [signedComparisonPositiveRanks_span, gap]

end OnlineReachabilityPreservers
