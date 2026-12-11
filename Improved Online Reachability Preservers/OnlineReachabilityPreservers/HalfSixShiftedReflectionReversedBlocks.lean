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

private theorem signedComparisonPositiveRanks_start_mod_of_base {L : ℕ}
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

end OnlineReachabilityPreservers
