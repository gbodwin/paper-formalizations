import OnlineReachabilityPreservers.HalfSixShiftedBoundaryBandPacking

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- A reflected pair of shifted ranks with the correct cut residue
has complementary block indices. -/
theorem shiftedQuotients_add_eq_of_reflected_ranks {L a b : ℕ}
    (positive : 0 < L) (aligned : (a + b) % L = L - 1) :
    a / L + b / L = (a + b) / L := by
  let residue := a % L + b % L
  have aLt := Nat.mod_lt a positive
  have bLt := Nat.mod_lt b positive
  have rem : residue % L = L - 1 := by
    simpa only [residue, Nat.mod_add_mod, Nat.add_mod_mod] using aligned
  have lower : residue < L := by
    by_contra! bad
    have difference : residue - L < L := by dsimp [residue]; omega
    rw [Nat.mod_eq_sub_mod bad, Nat.mod_eq_of_lt difference] at rem
    dsimp [residue] at rem
    omega
  have exactResidue : residue = L - 1 := by rwa [Nat.mod_eq_of_lt lower] at rem
  have first := Nat.mod_add_div a L
  have second := Nat.mod_add_div b L
  have total := Nat.mod_add_div (a + b) L
  rw [aligned] at total
  have product : L * (a / L + b / L) = L * ((a + b) / L) := by
    rw [Nat.mul_add]
    dsimp only [residue] at exactResidue
    omega
  exact Nat.eq_of_mul_eq_mul_left positive product

/-- Two pairs of reflected ranks with the same sum and aligned cut
residue cross exactly the same block boundaries in the two orders. -/
theorem shiftedQuotients_eq_iff_of_reflected_ranks {L a b c d : ℕ}
    (positive : 0 < L) (same : a + d = b + c) (aligned : (a + d) % L = L - 1) :
    a / L = b / L ↔ c / L = d / L := by
  have further : (b + c) % L = L - 1 := same ▸ aligned
  have first := shiftedQuotients_add_eq_of_reflected_ranks positive aligned
  have second := shiftedQuotients_add_eq_of_reflected_ranks positive further
  rw [same] at first
  omega


/-- With opposite phase signs, a common phase moves two rows by
opposite residues. -/
def shiftedSignedCommonHalfSixPhase {r L : ℕ} (origin : Fin r → Fin L)
    (sign : Fin r → Bool) (s : Fin L) (i : Fin r) : Fin L :=
  ⟨((origin i).val + (if sign i then s.val else L - s.val)) % L,
    Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

theorem shiftedSignedCommonHalfSixPhase_add_mod_eq {r L : ℕ} (origin : Fin r → Fin L)
    (sign : Fin r → Bool) (s : Fin L) {i j : Fin r} (different : sign i ≠ sign j) (a b : ℕ) :
    (a + (shiftedSignedCommonHalfSixPhase origin sign s i).val +
      (b + (shiftedSignedCommonHalfSixPhase origin sign s j).val)) % L =
      (a + (origin i).val + (b + (origin j).val)) % L := by
  let move (k : Fin r) := if sign k then s.val else L - s.val
  have moves : move i + move j = L := by
    have fit := s.isLt
    cases si : sign i <;> cases sj : sign j <;> simp [move, si, sj] at different ⊢
  have offset (k : Fin r) :
      (shiftedSignedCommonHalfSixPhase origin sign s k).val ≡ (origin k).val + move k [MOD L] :=
    Nat.mod_mod _ _
  have phases := ((Nat.ModEq.refl a).add (offset i)).add ((Nat.ModEq.refl b).add (offset j))
  change _ % L = _ % L at phases
  rw [phases]
  calc
    _ = (a + (origin i).val + (b + (origin j).val) + (move i + move j)) % L := by
      congr 1
      ac_rfl
    _ = _ := by rw [moves, Nat.add_mod_right]

/-- Opposite comparisons with reflected ranks and aligned origins
cross in both rows together throughout the signed phase cycle. -/
theorem shiftedSignedCommonHalfSixPhase_same_blocks_iff {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L)
    {i j : Fin r} {x y : Fin n} (different : sign i ≠ sign j)
    (reflection : (rows i).idxOf x + (rows j).idxOf x = (rows i).idxOf y + (rows j).idxOf y)
    (aligned : ((rows i).idxOf x + (origin i).val + ((rows j).idxOf x + (origin j).val)) % L = L - 1) :
    let block k v := ((rows k).idxOf v + (shiftedSignedCommonHalfSixPhase origin sign s k).val) / L
    block i x = block i y ↔ block j y = block j x := by
  let rank k v := (rows k).idxOf v + (shiftedSignedCommonHalfSixPhase origin sign s k).val
  have same : rank i x + rank j x = rank i y + rank j y := by
    dsimp only [rank]
    omega
  have residue : (rank i x + rank j x) % L = L - 1 :=
    (shiftedSignedCommonHalfSixPhase_add_mod_eq origin sign s different _ _).trans aligned
  exact shiftedQuotients_eq_iff_of_reflected_ranks (Nat.zero_lt_of_lt s.isLt) same residue


/-- The sign and origin requirements align reflected ranks on
every pair of opposite comparisons. -/
def HalfSixOppositeReflectionAligned {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) : Prop :=
  ∀ i j x y, i ≠ j → Before rows i x y → Before rows j y x →
    sign i ≠ sign j ∧
    (rows i).idxOf x + (rows j).idxOf x = (rows i).idxOf y + (rows j).idxOf y ∧
    ((rows i).idxOf x + (origin i).val + ((rows j).idxOf x + (origin j).val)) % L = L - 1

/-- Aligned reflected comparisons need no erasure, so a boundary
band suffices when all protected corner comparisons are short. -/
theorem halfSixJointPhaseCover_of_signed_reflection_and_short_corners {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (s : Fin L) (span : ℕ) (aligned : HalfSixOppositeReflectionAligned rows origin sign)
    (short : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y - (rows i).idxOf x ≤ span) :
    let offset := shiftedSignedCommonHalfSixPhase origin sign s
    HalfSixJointPhaseCover rows offset (halfSixShiftedBoundarySeed rows offset span) := by
  let offset := shiftedSignedCommonHalfSixPhase origin sign s
  have positive : 0 < L := Nat.zero_lt_of_lt s.isLt
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · intro i j x y apart forward reverse crossing live
    obtain ⟨different, reflected, residue⟩ := aligned i j x y apart forward reverse
    exact (crossing ((shiftedSignedCommonHalfSixPhase_same_blocks_iff rows origin sign s
      different reflected residue).mpr live)).elim
  · intro i x y role crossing
    exact Or.inr (mem_halfSixShiftedBoundarySeed_of_short_crossing rows offset span positive
      role.before crossing (short i x y role))


private def reflectedPhase {L : ℕ} (s : Fin L) : Fin L :=
  ⟨(L - s.val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

private theorem reflectedPhase_involutive {L : ℕ} : Function.Involutive (@reflectedPhase L) := by
  intro s
  apply Fin.ext
  change (L - (L - s.val) % L) % L = s.val
  by_cases zero : s.val = 0
  · simp [zero]
  · have fit := s.isLt
    rw [Nat.mod_eq_of_lt (show L - s.val < L by omega)]
    have back : L - (L - s.val) = s.val := by omega
    rw [back, Nat.mod_eq_of_lt fit]

private theorem shiftedSignedCommonHalfSixPhase_eq_local {r L : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i : Fin r) (s : Fin L) :
    shiftedSignedCommonHalfSixPhase origin sign s i =
      shiftedCommonHalfSixPhase origin (if sign i then s else reflectedPhase s) i := by
  apply Fin.ext
  cases h : sign i
  · simp only [shiftedSignedCommonHalfSixPhase, shiftedCommonHalfSixPhase, reflectedPhase,
      h, Bool.false_eq_true, ite_false]
    rw [Nat.mod_add_mod, Nat.add_comm]
  · simp [shiftedSignedCommonHalfSixPhase, shiftedCommonHalfSixPhase, h, Nat.add_comm]

private theorem card_halfSixSignedBoundaryPhases_eq_common {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (span : ℕ) (cell : Fin r × Fin n) :
    (univ.filter fun s : Fin L =>
      cell ∈ halfSixShiftedBoundarySeed rows (shiftedSignedCommonHalfSixPhase origin sign s) span).card =
    (univ.filter fun s : Fin L =>
      cell ∈ halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card := by
  let relabel (s : Fin L) := if sign cell.1 then s else reflectedPhase s
  have inv : Function.Involutive relabel := by
    intro s
    cases h : sign cell.1
    · simpa [relabel, h] using reflectedPhase_involutive s
    · simp [relabel, h]
  have sameMark (s : Fin L) :
      cell ∈ halfSixShiftedBoundarySeed rows (shiftedSignedCommonHalfSixPhase origin sign s) span ↔
        cell ∈ halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin (relabel s)) span := by
    simp only [halfSixShiftedBoundarySeed, mem_filter, relabel]
    rw [shiftedSignedCommonHalfSixPhase_eq_local]
  refine card_bij' (fun s _ => relabel s) (fun s _ => relabel s) ?_ ?_ ?_ ?_
  · intro s on
    exact mem_filter.mpr ⟨mem_univ _, (sameMark s).mp (mem_filter.mp on).2⟩
  · intro s on
    apply mem_filter.mpr
    refine ⟨mem_univ _, (sameMark (relabel s)).mpr ?_⟩
    rw [inv s]
    exact (mem_filter.mp on).2
  · exact fun s _ => inv s
  · exact fun s _ => inv s

/-- The signs preserve the exact erasure cost over a complete phase
cycle even though they change which constraints can cross. -/
theorem sum_halfSixSignedBoundarySeed_card_eq_common {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ) :
    (∑ s : Fin L, (halfSixShiftedBoundarySeed rows (shiftedSignedCommonHalfSixPhase origin sign s) span).card) =
      ∑ s : Fin L, (halfSixShiftedBoundarySeed rows (shiftedCommonHalfSixPhase origin s) span).card := by
  let occupied := pieceIncidences rows univ
  have transpose (profile : Fin L → Fin r → Fin L) :
      (∑ s : Fin L, (halfSixShiftedBoundarySeed rows (profile s) span).card) =
        ∑ cell ∈ occupied, (univ.filter fun s : Fin L =>
          cell ∈ halfSixShiftedBoundarySeed rows (profile s) span).card := by
    let marked (s : Fin L) (cell : Fin r × Fin n) :=
      cell ∈ halfSixShiftedBoundarySeed rows (profile s) span
    have occupiedFilter (s : Fin L) : occupied.filter (marked s) =
        halfSixShiftedBoundarySeed rows (profile s) span := by
      ext cell
      simp only [mem_filter, marked]
      exact and_iff_right_of_imp (fun on => filter_subset _ _ on)
    calc
      _ = ∑ s : Fin L, (occupied.filter (marked s)).card := by simp only [occupiedFilter]
      _ = ∑ cell ∈ occupied, (univ.filter fun s : Fin L => marked s cell).card := by
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
  rw [transpose, transpose]
  exact sum_congr rfl fun cell _ => card_halfSixSignedBoundaryPhases_eq_common rows origin sign span cell


/-- When reflected comparisons align and protected corners are
short, averaging the adaptive charges of the signed bands gives
the four output-average caps. -/
theorem regularization_list_output_average_half_six_of_signed_reflection
    {n p r L retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (positive : 0 < L) (span : ℕ) (aligned : HalfSixOppositeReflectionAligned rows origin sign)
    (short : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y - (rows i).idxOf x ≤ span)
    (fits : ∀ s : Fin L, (maskedShiftedHalfSixOccupied rows (L := L)
      (fun i => (shiftedSignedCommonHalfSixPhase origin sign s i).val)
      (halfSixShiftedBoundarySeed rows (shiftedSignedCommonHalfSixPhase origin sign s) span)).card ≤ p)
    (debit : let M := ∑ i, (rows i).length
      (M : ℚ) + (retention : ℚ) * (𝔼 s : Fin L,
        (halfSixAdaptiveSurvivingCharge rows (shiftedSignedCommonHalfSixPhase origin sign s)
          (halfSixShiftedBoundarySeed rows (shiftedSignedCommonHalfSixPhase origin sign s) span) : ℚ)) ≤
          (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let charge s := halfSixAdaptiveSurvivingCharge rows (phase s)
      (halfSixShiftedBoundarySeed rows (phase s) span)
  let mean := 𝔼 s : Fin L, (charge s : ℚ)
  have inhabited : (univ : Finset (Fin L)).Nonempty := ⟨⟨0, positive⟩, mem_univ _⟩
  obtain ⟨s, _, cheap⟩ := exists_le_of_expect_le inhabited (show mean ≤ mean from le_rfl)
  have cover := halfSixJointPhaseCover_of_signed_reflection_and_short_corners rows origin sign s
    span aligned short
  have limit := halfSixMinimumAdaptiveFittingCharge_le rows p (phase s) cover (fits s)
  have minimum : (halfSixMinimumAdaptiveFittingCharge rows p (phase s) : ℚ) ≤ mean := by
    exact (show (halfSixMinimumAdaptiveFittingCharge rows p (phase s) : ℚ) ≤ (charge s : ℚ)
      by exact_mod_cast limit).trans cheap
  apply regularization_list_output_average_half_six_of_minimum_adaptive_charge rows simple half
    {phase s} (singleton_nonempty _)
  rw [Finset.expect_singleton]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left minimum (Nat.cast_nonneg retention)) _).trans debit

end OnlineReachabilityPreservers
