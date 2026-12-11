import OnlineReachabilityPreservers.HalfSixShiftedReflectionEqualSpan

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators

/-- The total one-way charge of a block of length `m` reversed consecutive ranks
on two rows with opposing signs. Their starting ranks may differ. -/
theorem signedOppositeCrossing_sum_reversed_blocks_of_pos_neg {r L : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i j : Fin r)
    (positive : 0 < L) (pos : sign i = true) (neg : sign j = false)
    (m baseI baseJ : ℕ) :
    let d := L - 1 - ((baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val)) % L
    (∑ pair ∈ ((range m).product (range m)).filter (fun p => p.1 < p.2),
      (univ.filter fun s : Fin L =>
        let phase := shiftedSignedCommonHalfSixPhase origin sign s
        (baseI + pair.1 + (phase i).val) / L ≠ (baseI + pair.2 + (phase i).val) / L ∧
        (baseJ + (m - 1 - pair.2) + (phase j).val) / L =
          (baseJ + (m - 1 - pair.1) + (phase j).val) / L).card) =
      ∑ g ∈ range m, if g = 0 then 0 else
        let w := min L g
        (m - g) * min (min w (L - w)) (min d (L - d)) := by
  let d := L - 1 - ((baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val)) % L
  let charge (g : ℕ) :=
    let w := min L g
    min (min w (L - w)) (min d (L - d))
  change _ = ∑ g ∈ range m, if g = 0 then 0 else (m - g) * charge g
  rw [← sum_rank_pairs_by_gap m charge]
  apply sum_congr rfl
  rintro ⟨x,y⟩ on
  obtain ⟨bounds, order⟩ := mem_filter.mp on
  obtain ⟨xLt, yLt⟩ := mem_product.mp bounds
  rw [mem_range] at xLt yLt
  have ordered : baseI + x ≤ baseI + y := by dsimp only at order; omega
  have reversed : baseJ + (m - 1 - y) ≤ baseJ + (m - 1 - x) := by dsimp only at order; omega
  have gap : baseI + y - (baseI + x) =
      baseJ + (m - 1 - x) - (baseJ + (m - 1 - y)) := by omega
  have reflected : (baseI + x + (origin i).val) + (baseJ + (m - 1 - x) + (origin j).val) =
      (baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val) := by omega
  have width : baseI + y - (baseI + x) = y - x := by omega
  rw [signedOppositeCrossing_count_of_equal_gap_of_pos_neg origin sign i j
    positive ordered reversed gap pos neg]
  simp only [reflected, width, charge, d]

theorem signedComparisonPositiveRanks_start_mod_of_base {L : ℕ}
    (positive : 0 < L) (o : Fin L) (sign : Bool) (base a b : ℕ) :
    let normalized : Fin L := ⟨(base + o.val) % L, Nat.mod_lt _ positive⟩
    (signedComparisonPositiveRanks o sign (base + a) (base + b)).1 % L =
      (signedComparisonPositiveRanks normalized sign a b).1 % L := by
  have shift (rank : ℕ) :
      (base + rank + o.val) % L = (rank + (base + o.val) % L) % L := by
    rw [Nat.add_mod_mod rank (base + o.val) L]
    congr 1
    omega
  cases sign <;> simp only [signedComparisonPositiveRanks, Bool.false_eq_true, ite_true, ite_false, shift]

/-- Starting ranks of a reversed block can be absorbed into the
two row origins without changing the comparison charge. -/
theorem commonPhaseCrossingOnlyCount_signed_eq_of_block_bases {L : ℕ}
    (positive : 0 < L) (o p : Fin L) (s t : Bool) (baseI baseJ a b c d : ℕ) :
    let o' : Fin L := ⟨(baseI + o.val) % L, Nat.mod_lt _ positive⟩
    let p' : Fin L := ⟨(baseJ + p.val) % L, Nat.mod_lt _ positive⟩
    let f := signedComparisonPositiveRanks o s (baseI + a) (baseI + b)
    let g := signedComparisonPositiveRanks p t (baseJ + c) (baseJ + d)
    let f' := signedComparisonPositiveRanks o' s a b
    let g' := signedComparisonPositiveRanks p' t c d
    commonPhaseCrossingOnlyCount L f.1 f.2 g.1 g.2 =
      commonPhaseCrossingOnlyCount L f'.1 f'.2 g'.1 g'.2 := by
  simp only [commonPhaseCrossingOnlyCount, signedComparisonPositiveRanks_span, Nat.add_sub_add_left]
  rw [signedComparisonPositiveRanks_start_mod_of_base positive o s baseI a b,
      signedComparisonPositiveRanks_start_mod_of_base positive p t baseJ c d]

private theorem sum_clipped_cyclic_gaps (L d : ℕ) (small : 2*d ≤ L) :
    (∑ g ∈ range L, min (min g (L-g)) d) = d*(L-d) := by
  induction d with
  | zero => simp
  | succ d inductionHypothesis =>
    have localTerm (g : ℕ) : min (min g (L-g)) (d+1) = min (min g (L-g)) d +
        if d+1 ≤ g ∧ d+1 ≤ L-g then 1 else 0 := by
      by_cases middle : d+1 ≤ g ∧ d+1 ≤ L-g
      · simp only [ite_eq_left middle, min_eq_right (le_min middle.1 middle.2),
          min_eq_right (le_min (by omega : d ≤ g) (by omega : d ≤ L-g))]
      · have short : min g (L-g) ≤ d := by omega
        rw [ite_eq_right middle, min_eq_left short, min_eq_left (short.trans (by omega)), Nat.add_zero]
    have segment : (range L).filter (fun g => d+1 ≤ g ∧ d+1 ≤ L-g) = Ico (d+1) (L-d) := by
      ext g
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    simp_rw [localTerm]
    rw [sum_add_distrib, inductionHypothesis (by omega), ← sum_filter, segment, sum_const, Nat.card_Ico,
      smul_eq_mul, Nat.mul_one]
    have sub : L-d = L-(d+1)+1 := by omega
    conv_lhs => rw [sub, Nat.mul_add, Nat.mul_one]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem weighted_sum_clipped_cyclic_gaps (L d m : ℕ) (small : 2*d ≤ L) (long : L ≤ m) :
    2 * (∑ g ∈ range L, (m-g)*min (min g (L-g)) d) = (2*m-L) * (d*(L-d)) := by
  let charge (g : ℕ) := min (min g (L-g)) d
  let positive := Ico 1 L
  have reflect (g : ℕ) (on : g ∈ positive) : L-g ∈ positive := by
    simp only [positive, mem_Ico] at on ⊢
    omega
  have reverseSum : (∑ g ∈ positive, (m-g)*charge g) =
      ∑ g ∈ positive, (m-(L-g))*charge g := by
    apply sum_bij (fun g _ => L-g)
    · exact reflect
    · intro a aOn b bOn equal
      simp only [positive, mem_Ico] at aOn bOn
      omega
    · intro b on
      refine ⟨L-b,reflect _ on,?_⟩
      simp only [positive, mem_Ico] at on
      omega
    · intro g on
      have le : g ≤ L := by
        simp only [positive, mem_Ico] at on
        omega
      simp only [charge, Nat.sub_sub_self le, min_comm (L-g) g]
  have dropZero (f : ℕ → ℕ) (zero : f 0 = 0) :
      (∑ g ∈ range L, f g) = ∑ g ∈ positive, f g := by
    have filterRange : positive = (range L).filter (fun g => g ≠ 0) := by
      ext g
      simp only [positive, mem_Ico, mem_filter, mem_range]
      omega
    rw [filterRange, sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases hz : g = 0 <;> simp [hz,zero]
  change 2*(∑ g ∈ range L, (m-g)*charge g) = _
  rw [dropZero _ (by simp [charge]), two_mul]
  conv_lhs => rhs; rw [reverseSum]
  rw [← sum_add_distrib]
  calc
    _ = ∑ g ∈ positive, (2*m-L)*charge g := by
      apply sum_congr rfl
      intro g on
      rw [← Nat.add_mul]
      simp only [positive, mem_Ico] at on
      congr 1
      omega
    _ = _ := by
      rw [← mul_sum, ← dropZero charge (by simp [charge]), sum_clipped_cyclic_gaps L d small]

/-- For a reversed block at least as long as the common width, the doubled
single-direction charge is the product of the reflected gap factor and
`2*m-L`. This also applies when the width is odd. -/
theorem two_mul_signedOppositeCrossing_sum_reversed_blocks_of_pos_neg {r L : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i j : Fin r)
    (positive : 0 < L) (pos : sign i = true) (neg : sign j = false)
    (m baseI baseJ : ℕ) (long : L ≤ m) :
    let residue := L - 1 - ((baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val)) % L
    let d := min residue (L-residue)
    2 * (∑ pair ∈ ((range m).product (range m)).filter (fun p => p.1 < p.2),
      (univ.filter fun s : Fin L =>
        let phase := shiftedSignedCommonHalfSixPhase origin sign s
        (baseI + pair.1 + (phase i).val) / L ≠ (baseI + pair.2 + (phase i).val) / L ∧
        (baseJ + (m - 1 - pair.2) + (phase j).val) / L =
          (baseJ + (m - 1 - pair.1) + (phase j).val) / L).card) =
      (2*m-L)*(d*(L-d)) := by
  let residue := L - 1 - ((baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val)) % L
  let d := min residue (L-residue)
  have ds : 2*d ≤ L := by
    have head : d ≤ residue := min_le_left _ _
    have tail : d ≤ L-residue := min_le_right _ _
    omega
  dsimp only
  rw [signedOppositeCrossing_sum_reversed_blocks_of_pos_neg origin sign i j positive pos neg]
  let term (g : ℕ) := if g = 0 then 0 else
    let w := min L g
    (m-g)*min (min w (L-w)) d
  change 2 * (∑ g ∈ range m, term g) = (2*m-L)*(d*(L-d))
  have crop : (∑ g ∈ range L, term g) = ∑ g ∈ range m, term g := by
    apply sum_subset (range_subset_range.mpr long)
    intro g _ outside
    have large : L ≤ g := by simpa [mem_range] using outside
    simp [term, min_eq_left large]
  rw [← crop]
  have plain : (∑ g ∈ range L, term g) = ∑ g ∈ range L, (m-g)*min (min g (L-g)) d := by
    apply sum_congr rfl
    intro g on
    have gLe : g ≤ L := (mem_range.mp on).le
    by_cases zero : g = 0
    · simp [zero,term]
    · simp [term, zero, min_eq_right gLe]
  rw [plain, weighted_sum_clipped_cyclic_gaps L d m ds long]

/-- A reversed block can pay for its shorter fitting band when the
weighted gap sum is large enough relative to the whole source row. -/
theorem signedOppositeCrossing_sum_reversed_blocks_pays_shorter_band {r L : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i j : Fin r)
    (positive : 0 < L) (pos : sign i = true) (neg : sign j = false)
    (m baseI baseJ len : ℕ) (long : L ≤ m) :
    let residue := L - 1 - ((baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val)) % L
    let d := min residue (L-residue)
    2*len ≤ (2*m-L)*(L-d) →
    len*d ≤ ∑ pair ∈ ((range m).product (range m)).filter (fun p => p.1 < p.2),
      (univ.filter fun s : Fin L =>
        let phase := shiftedSignedCommonHalfSixPhase origin sign s
        (baseI + pair.1 + (phase i).val) / L ≠ (baseI + pair.2 + (phase i).val) / L ∧
        (baseJ + (m - 1 - pair.2) + (phase j).val) / L =
          (baseJ + (m - 1 - pair.1) + (phase j).val) / L).card := by
  intro residue d price
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  rw [two_mul_signedOppositeCrossing_sum_reversed_blocks_of_pos_neg origin sign i j positive pos neg
    m baseI baseJ long]
  change 2*(len*d) ≤ (2*m-L)*(d*(L-d))
  calc
    _ = (2*len)*d := by ring
    _ ≤ ((2*m-L)*(L-d))*d := Nat.mul_le_mul_right d price
    _ = _ := by ring

end OnlineReachabilityPreservers
