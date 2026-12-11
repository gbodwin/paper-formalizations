import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricErrors
import OnlineReachabilityPreservers.HalfSixShiftedReflectionEqualSpan

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

private def asymmetricBoundaryResidues (L head tail : ℕ) : Finset ℕ :=
  range (min L head) ∪ Ico (L - tail) L

private theorem mem_asymmetricBoundaryResidues {L head tail k : ℕ} :
    k ∈ asymmetricBoundaryResidues L head tail ↔ k < L ∧ (k < head ∨ L - k ≤ tail) := by
  simp only [asymmetricBoundaryResidues, mem_union, mem_range, mem_Ico, lt_min_iff]
  omega

private theorem card_asymmetricBoundaryResidues (L head tail : ℕ) :
    (asymmetricBoundaryResidues L head tail).card = min L (head + tail) := by
  by_cases saturated : L ≤ head + tail
  · have all : asymmetricBoundaryResidues L head tail = range L := by
      ext k
      rw [mem_asymmetricBoundaryResidues, mem_range]
      omega
    rw [all, card_range, min_eq_left saturated]
  · have small : head ≤ L := by omega
    unfold asymmetricBoundaryResidues
    rw [min_eq_right small, card_union_of_disjoint, card_range, Nat.card_Ico, min_eq_right (by omega)]
    · omega
    · exact disjoint_left.mpr fun k low high => by
        have first := mem_range.mp low
        have second := (mem_Ico.mp high).1
        omega

/-- At each row, mark independently specified numbers of residues at the
start and end of the blocks. -/
noncomputable def halfSixAsymmetricBoundaryBand {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) (head tail : Fin r → ℕ) : Finset (Fin r × Fin n) :=
  (pieceIncidences rows univ).filter fun cell =>
    let v := ((rows cell.1).idxOf cell.2 + (offset cell.1).val) % L
    v < head cell.1 ∨ L - v ≤ tail cell.1

theorem halfSixAsymmetricBoundaryBand_eq_twoSided {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L) (T : Fin r → ℕ) :
    halfSixAsymmetricBoundaryBand rows offset T T = halfSixRowwiseTwoSidedBoundaryBand rows offset T := rfl

private theorem card_signedAsymmetricBoundaryPhases {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    (head tail : Fin r → ℕ) {cell : Fin r × Fin n}
    (occupied : cell ∈ pieceIncidences rows univ) :
    (univ.filter fun s : Fin L =>
      cell ∈ halfSixAsymmetricBoundaryBand rows (shiftedSignedCommonHalfSixPhase origin sign s) head tail).card =
      min L (head cell.1 + tail cell.1) := by
  let rank := (rows cell.1).idxOf cell.2
  let offset (s : Fin L) := shiftedSignedCommonHalfSixPhase origin sign s cell.1
  let residue (s : Fin L) : Fin L := ⟨(rank + (offset s).val) % L, Nat.mod_lt _ positive⟩
  have one : Function.Injective residue := by
    intro a b same
    apply shiftedSignedCommonHalfSixPhase_row_injective origin sign cell.1
    apply Fin.ext
    have eq : rank + (offset a).val ≡ rank + (offset b).val [MOD L] := congrArg Fin.val same
    have reduced := Nat.ModEq.add_left_cancel' rank eq
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (offset a).isLt, Nat.mod_eq_of_lt (offset b).isLt] using reduced
  have onto := Finite.surjective_of_injective one
  have hits (s : Fin L) :
      cell ∈ halfSixAsymmetricBoundaryBand rows (shiftedSignedCommonHalfSixPhase origin sign s) head tail ↔
      (residue s).val ∈ asymmetricBoundaryResidues L (head cell.1) (tail cell.1) := by
    rw [halfSixAsymmetricBoundaryBand, mem_filter, mem_asymmetricBoundaryResidues]
    change (cell ∈ pieceIncidences rows univ ∧
      ((residue s).val < head cell.1 ∨ L - (residue s).val ≤ tail cell.1)) ↔
      (residue s).val < L ∧ ((residue s).val < head cell.1 ∨ L - (residue s).val ≤ tail cell.1)
    simp only [occupied, (residue s).isLt, true_and]
  rw [← card_asymmetricBoundaryResidues]
  refine card_bij (fun s _ => (residue s).val) ?_ ?_ ?_
  · exact fun s on => (hits s).mp (mem_filter.mp on).2
  · exact fun a _ b _ same => one (Fin.ext same)
  · intro k on
    obtain ⟨s, eq⟩ := onto ⟨k, (mem_asymmetricBoundaryResidues.mp on).1⟩
    have rankEq : (residue s).val = k := congrArg Fin.val eq
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, (hits s).mpr (rankEq.symm ▸ on)⟩, rankEq⟩

/-- The cost per row is its length times the sum of its two widths,
clipped at one full block. This is exact across the signed phases. -/
theorem sum_halfSixAsymmetricBoundaryBand_card {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (positive : 0 < L) (head tail : Fin r → ℕ) :
    (∑ s : Fin L, (halfSixAsymmetricBoundaryBand rows
      (shiftedSignedCommonHalfSixPhase origin sign s) head tail).card) =
      ∑ i, min L (head i + tail i) * (rows i).length := by
  let occupied := pieceIncidences rows univ
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let marked (s : Fin L) (cell : Fin r × Fin n) :=
    cell ∈ halfSixAsymmetricBoundaryBand rows (phase s) head tail
  let charge (i : Fin r) := min L (head i + tail i)
  have filterEq (s : Fin L) : occupied.filter (marked s) =
      halfSixAsymmetricBoundaryBand rows (phase s) head tail := by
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
      exact card_signedAsymmetricBoundaryPhases rows origin sign positive head tail on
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

/-- If equal-length comparisons are shifted by a fixed phase displacement,
a one-way crossing puts the first source endpoint next to the upper
boundary and the second source endpoint next to the lower boundary.
The two respective widths add up to the block width. -/
theorem phasedComparison_crossing_only_boundary_sides_of_equal_gap
    {L a b c d : ℕ} (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d)
    (gap : b - a = d - c) (s : Fin L)
    (cross : (a+s.val)/L ≠ (b+s.val)/L) (survives : (c+s.val)/L = (d+s.val)/L) :
    let shift := (c % L + L - a % L) % L
    L - (a+s.val)%L ≤ shift ∧ (b+s.val)%L < L - shift := by
  let shift := (c % L + L - a % L) % L
  let r := (a+s.val)%L
  let g := b - a
  have hr : r < L := Nat.mod_lt _ positive
  have shiftLt : shift < L := Nat.mod_lt _ positive
  have regions := (phasedComparison_crossing_only_iff_mem_residues positive forward reverse s).mp
    ⟨cross, survives⟩
  change r ∈ Ico (L-min L g) (L-min L (d-c)-shift) ∪
    Ico (max (L-min L g) (L-shift)) (min L (L+(L-min L (d-c))-shift)) at regions
  rw [← gap] at regions
  have sides : max (L - min L g) (L - shift) ≤ r ∧
      r < min L (L + (L - min L g) - shift) := by
    rcases mem_union.mp regions with first | second
    · obtain ⟨low, high⟩ := mem_Ico.mp first
      omega
    · exact mem_Ico.mp second
  have ltWidth : g < L := by
    by_contra! wide
    rw [min_eq_left wide] at sides
    obtain ⟨near, bound⟩ := sides
    have lower := (le_max_right (L-L) (L-shift)).trans near
    have upper := bound.trans_le (min_le_right L (L+(L-L)-shift))
    omega
  rw [min_eq_right ltWidth.le] at sides
  obtain ⟨lower,upper⟩ := sides
  have left := (le_max_right (L-g) (L-shift)).trans lower
  have crosses := (le_max_left (L-g) (L-shift)).trans lower
  have bound := upper.trans_le (min_le_right L (L+(L-g)-shift))
  have finish : (b+s.val)%L = (r+g)%L := by
    dsimp only [r,g]
    rw [Nat.mod_add_mod]
    congr 1
    omega
  rw [finish, Nat.mod_eq_sub_mod (show L ≤ r+g by omega),
    Nat.mod_eq_of_lt (show r+g-L < L by omega)]
  omega


private theorem residue_sum_eq_width_sub_one {L a b : ℕ} (positive : 0 < L)
    (aligned : (a + b) % L = L - 1) : a % L + b % L = L - 1 := by
  have ha := Nat.mod_lt a positive
  have hb := Nat.mod_lt b positive
  rw [Nat.add_mod a b L] at aligned
  by_cases wrap : L ≤ a % L + b % L
  · rw [Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt (show a % L + b % L - L < L by omega)] at aligned
    omega
  · rwa [Nat.mod_eq_of_lt (Nat.lt_of_not_ge wrap)] at aligned

private theorem negativeSignedComparison_complement_residues {r L a b : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (i : Fin r)
    (direction : sign i = false) (ordered : a ≤ b) :
    let f := shiftedSignedCommonHalfSixPhase origin sign s i
    let p := signedComparisonPositiveRanks (origin i) (sign i) a b
    (p.1 + s.val) % L + (b + f.val) % L = L - 1 ∧
    (p.2 + s.val) % L + (a + f.val) % L = L - 1 := by
  have positive := Nat.zero_lt_of_lt s.isLt
  have hs := s.isLt
  have hb := Nat.mod_lt (b + (origin i).val) positive
  let first := L - 1 - (b + (origin i).val) % L
  let step := (origin i).val + (L - s.val)
  simp only [shiftedSignedCommonHalfSixPhase, signedComparisonPositiveRanks, direction,
    Bool.false_eq_true, ite_false]
  change (first+s.val)%L + (b+step%L)%L = L-1 ∧
      (first+(b-a)+s.val)%L + (a+step%L)%L = L-1
  -- The representative swaps the endpoints and complements each residue.
  rw [Nat.add_mod_mod, Nat.add_mod_mod]
  have sumFirst : first+s.val + (b+step) = (b+(origin i).val)+first+L := by
    dsimp only [step]
    omega
  have sumSecond : first+(b-a)+s.val + (a+step) = first+s.val + (b+step) := by omega
  have aligned : (first+s.val + (b+step))%L = L-1 := by
    rw [sumFirst, Nat.add_mod_right, ← Nat.mod_add_mod (b + (origin i).val) L first]
    have endAtBoundary : (b + (origin i).val) % L + first = L - 1 := by
      dsimp only [first]
      omega
    rw [endAtBoundary, Nat.mod_eq_of_lt (by omega : L-1 < L)]
  exact ⟨residue_sum_eq_width_sub_one positive aligned,
    residue_sum_eq_width_sub_one positive (by rw [sumSecond]; exact aligned)⟩

/-- The tail width needed for the first comparison, measured in its
original direction. Its complement is a sufficient head width. -/
def signedComparisonTailWidth {L : ℕ} (originI originJ : Fin L) (signI signJ : Bool)
    (a b c d : ℕ) : ℕ :=
  let p := signedComparisonPositiveRanks originI signI a b
  let q := signedComparisonPositiveRanks originJ signJ c d
  let shift := (q.1 % L + L - p.1 % L) % L
  if signI then shift else (L - shift) % L

/-- After converting to the common positive phase, the displacement
gives two complementary one-sided bands for the original source
comparison. Either indicated endpoint covers every such crossing. -/
theorem signedComparison_crossing_only_boundary_sides_of_equal_gap
    {r L a b c d : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (i j : Fin r)
    (forward : a ≤ b) (reverse : c ≤ d) (gap : b - a = d - c)
    (cross : (a+(shiftedSignedCommonHalfSixPhase origin sign s i).val)/L ≠
      (b+(shiftedSignedCommonHalfSixPhase origin sign s i).val)/L)
    (survives : (c+(shiftedSignedCommonHalfSixPhase origin sign s j).val)/L =
      (d+(shiftedSignedCommonHalfSixPhase origin sign s j).val)/L) :
    let f := shiftedSignedCommonHalfSixPhase origin sign s i
    let width := signedComparisonTailWidth (origin i) (origin j) (sign i) (sign j) a b c d
    L-(a+f.val)%L ≤ width ∧ (b+f.val)%L < L-width := by
  let f := shiftedSignedCommonHalfSixPhase origin sign s i
  let p := signedComparisonPositiveRanks (origin i) (sign i) a b
  let q := signedComparisonPositiveRanks (origin j) (sign j) c d
  let shift := (q.1 % L + L - p.1 % L) % L
  have positive := Nat.zero_lt_of_lt s.isLt
  have shiftLt : shift < L := Nat.mod_lt _ positive
  have positiveCross : (p.1+s.val)/L ≠ (p.2+s.val)/L :=
    fun same => cross ((signedComparison_same_blocks_iff_positiveRanks origin sign s i forward).mpr same)
  have positiveSurvives : (q.1+s.val)/L = (q.2+s.val)/L :=
    (signedComparison_same_blocks_iff_positiveRanks origin sign s j reverse).mp survives
  have positiveGap : p.2-p.1 = q.2-q.1 := by
    simpa only [p, q, signedComparisonPositiveRanks_span] using gap
  have ⟨nearFirst, nearSecond⟩ := phasedComparison_crossing_only_boundary_sides_of_equal_gap positive
    (signedComparisonPositiveRanks_ordered _ _ forward) (signedComparisonPositiveRanks_ordered _ _ reverse)
    positiveGap s positiveCross positiveSurvives
  change L - (p.1+s.val)%L ≤ shift at nearFirst
  change (p.2+s.val)%L < L-shift at nearSecond
  change L-(a+f.val)%L ≤ (if sign i then shift else (L-shift)%L) ∧
    (b+f.val)%L < L-(if sign i then shift else (L-shift)%L)
  cases direction : sign i
  · obtain ⟨firstComplement,secondComplement⟩ :=
      negativeSignedComparison_complement_residues origin sign s i direction forward
    change (p.1+s.val)%L + (b+f.val)%L = L-1 at firstComplement
    change (p.2+s.val)%L + (a+f.val)%L = L-1 at secondComplement
    have pLt := Nat.mod_lt (p.1+s.val) positive
    have residualLt : L-shift < L := by omega
    simp only [Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt residualLt]
    omega
  · have sameResidue (x : ℕ) :
        (x+f.val)%L = (x+(origin i).val+s.val)%L := by
      simp only [f, shiftedSignedCommonHalfSixPhase, direction, ite_true, Nat.add_mod_mod, Nat.add_assoc]
    have first : (p.1+s.val)%L = (a+f.val)%L := by
      simpa only [p, signedComparisonPositiveRanks, direction, ite_true] using (sameResidue a).symm
    have second : (p.2+s.val)%L = (b+f.val)%L := by
      simpa only [p, signedComparisonPositiveRanks, direction, ite_true] using (sameResidue b).symm
    rw [first] at nearFirst
    rw [second] at nearSecond
    simpa only [direction, ite_true] using And.intro nearFirst nearSecond

/-- Outside saturation, either an equal-gap displacement or a
reflected rank with independent endpoint errors certifies coverage. -/
def halfSixOppositeCaseFitsAsymmetricBand {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (head tail : Fin r → ℕ)
    (pair : Fin r × Fin r × Fin n × Fin n) : Prop :=
  let ⟨i, j, x, y⟩ := pair
  let a := (rows i).idxOf x
  let b := (rows i).idxOf y
  let c := (rows j).idxOf y
  let d := (rows j).idxOf x
  let width := signedComparisonTailWidth (origin i) (origin j) (sign i) (sign j) a b c d
  L ≤ head i + tail i ∨ (b - a = d - c ∧ (width ≤ tail i ∨ L - width ≤ head i)) ∨
    halfSixOppositeCaseFitsAsymmetricReflection rows origin sign head tail pair

/-- Equal head and tail widths admit every case of the original
rowwise two-sided band, including whole-row saturation. -/
theorem halfSixOppositeCaseFitsAsymmetricBand_of_twoSided {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (T : Fin r → ℕ) (pair : Fin r × Fin r × Fin n × Fin n)
    (fit : halfSixOppositeCaseFitsRowwiseBand rows origin sign T pair) :
    halfSixOppositeCaseFitsAsymmetricBand rows origin sign T T pair := by
  rcases pair with ⟨i,j,x,y⟩
  rcases fit with aligned | saturated
  · exact Or.inr (Or.inr aligned)
  · exact Or.inl (by simpa only [Nat.two_mul] using saturated)

/-- Blend a source band with individually marked exceptional pairs and
the existing corner repair. -/
noncomputable def halfSixAsymmetricBandRepairMask {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L)
    (head tail : Fin r → ℕ) (span : ℕ) (covered : Fin r × Fin r × Fin n × Fin n → Prop) :
    Finset (Fin r × Fin n) :=
  let phase := shiftedSignedCommonHalfSixPhase origin sign s
  halfSixCornerRepairMask rows phase span ∪
    (halfSixAsymmetricBoundaryBand (halfSixRowsForBand rows covered) phase head tail ∪
      halfSixOppositeRepairMaskOn rows phase (halfSixOppositeCasesOutside rows covered))

theorem halfSixAsymmetricBandRepairMask_is_cover {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L)
    (head tail : Fin r → ℕ) (span : ℕ) (covered : Fin r × Fin r × Fin n × Fin n → Prop)
    (fit : ∀ pair ∈ halfSixSignedOppositeCases rows, covered pair →
      halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail pair) :
    HalfSixJointPhaseCover rows (shiftedSignedCommonHalfSixPhase origin sign s)
      (halfSixAsymmetricBandRepairMask rows origin sign s head tail span covered) := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign s
  let restricted := halfSixRowsForBand rows covered
  let chosen := halfSixSourceRowsForBand rows covered
  let exceptional := halfSixOppositeCasesOutside rows covered
  have positive := Nat.zero_lt_of_lt s.isLt
  have retained (i : Fin r) (on : i ∈ chosen) : restricted i = rows i := ite_eq_left on
  have bandSupport : halfSixAsymmetricBoundaryBand restricted phase head tail ⊆ pieceIncidences rows univ := by
    intro cell on
    obtain ⟨_, present⟩ := mem_pieceIncidences.mp (mem_filter.mp on).1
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
          (near : ((rows i).idxOf v + (phase i).val) % L < head i ∨
            L - ((rows i).idxOf v + (phase i).val) % L ≤ tail i) :
          (i, v) ∈ halfSixAsymmetricBandRepairMask rows origin sign s head tail span covered := by
        apply mem_union_right
        apply mem_union_left
        apply mem_filter.mpr
        change ((i, v) ∈ pieceIncidences restricted univ) ∧ _
        have member : (i, v) ∈ pieceIncidences restricted univ :=
          mem_pieceIncidences.mpr ⟨mem_univ _, by simpa only [retained i source] using present⟩
        refine ⟨member, ?_⟩
        change ((restricted i).idxOf v + (phase i).val) % L < head i ∨
          L - ((restricted i).idxOf v + (phase i).val) % L ≤ tail i
        simpa only [retained i source] using near
      rcases fit _ raw selected with saturated | ⟨gap, side⟩ | ⟨different, boundary⟩
      · refine Or.inl (asBand x forward.1 ?_)
        have small := Nat.mod_lt ((rows i).idxOf x + (phase i).val) positive
        omega
      · have near := signedComparison_crossing_only_boundary_sides_of_equal_gap origin sign s i j
          forward.2.2.le reverse.2.2.le gap cross survives
        rcases side with first | last
        · exact Or.inl (asBand x forward.1 (Or.inr (near.1.trans first)))
        · exact Or.inr (Or.inl (asBand y forward.2.1 (Or.inl (near.2.trans_le last))))
      · obtain ⟨h, aligned, left, right⟩ :=
          (exists_aligned_reflectionRank_with_independent_errors_iff positive).mpr boundary
        have nearby := signed_crossing_only_implies_reflected_asymmetric_boundary_error origin sign s i j different
          forward.2.2.le reverse.2.2.le aligned left right cross survives
        rcases nearby with nearStart | nearFinish
        · exact Or.inl (asBand x forward.1 (Or.inr nearStart))
        · exact Or.inr (Or.inl (asBand y forward.2.1 (Or.inl nearFinish)))
    · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(i, j, x, y),
        mem_filter.mpr ⟨mem_filter.mpr ⟨raw, selected⟩, cross, survives⟩, rfl⟩)))
  · intro i x y role cross
    exact (halfSixCornerRepairMask_hits rows phase positive span role cross).imp
      (mem_union_left _) (mem_union_left _)

/-- Charge the row-dependent band only on sources of selected comparisons.
Other comparisons retain their usual phase-count debit. -/
noncomputable def halfSixAsymmetricBandRepairDebit {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (head tail : Fin r → ℕ) (span : ℕ)
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) : ℕ :=
  (∑ i, let clipped := min (min L span) (rows i).length
    clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
    halfSixSignedLongCornerDebit rows L span +
    (∑ i, min L (head i + tail i) * (halfSixRowsForBand rows covered i).length) +
    halfSixSignedOppositePairDebitOn rows origin sign (halfSixOppositeCasesOutside rows covered)


/-- Equal head and tail widths charge exactly the old two-sided
debit on the same selected cases. -/
theorem halfSixAsymmetricBandRepairDebit_eq_rowwise {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (T : Fin r → ℕ) (span : ℕ) (covered : Fin r × Fin r × Fin n × Fin n → Prop) :
    halfSixAsymmetricBandRepairDebit rows origin sign T T span covered =
      halfSixRowwiseBandRepairDebit rows origin sign T span covered := by
  simp only [halfSixAsymmetricBandRepairDebit, halfSixRowwiseBandRepairDebit, Nat.two_mul]

theorem sum_halfSixAsymmetricBandRepairMask_card_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    (head tail : Fin r → ℕ) (span : ℕ)
    (covered : Fin r × Fin r × Fin n × Fin n → Prop) :
    (∑ s : Fin L, (halfSixAsymmetricBandRepairMask rows origin sign s head tail span covered).card) ≤
      halfSixAsymmetricBandRepairDebit rows origin sign head tail span covered := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let restricted := halfSixRowsForBand rows covered
  let exceptional := halfSixOppositeCasesOutside rows covered
  have sparseSimple (i : Fin r) : (restricted i).Nodup := by
    by_cases kept : i ∈ halfSixSourceRowsForBand rows covered
    · simpa only [restricted, halfSixRowsForBand, ite_eq_left kept] using simple i
    · simp only [restricted, halfSixRowsForBand, ite_eq_right kept, List.nodup_nil]
  have corners := sum_halfSixCornerRepairMask_card_le rows origin sign positive span
  rw [sum_halfSixShiftedBoundarySeed_card_eq_row_lengths rows simple origin positive span] at corners
  have band := sum_halfSixAsymmetricBoundaryBand_card restricted sparseSimple origin sign positive head tail
  have opposites := sum_halfSixOppositeRepairMaskOn_card_le rows origin sign positive
    (cases := exceptional) (filter_subset _ _)
  calc
    _ ≤ ∑ s : Fin L, ((halfSixCornerRepairMask rows (phase s) span).card +
        (halfSixAsymmetricBoundaryBand restricted (phase s) head tail).card +
        (halfSixOppositeRepairMaskOn rows (phase s) exceptional).card) := by
      apply sum_le_sum
      intro s _
      let c := halfSixCornerRepairMask rows (phase s) span
      let b := halfSixAsymmetricBoundaryBand restricted (phase s) head tail
      let o := halfSixOppositeRepairMaskOn rows (phase s) exceptional
      change (c ∪ (b ∪ o)).card ≤ c.card + b.card + o.card
      exact ((card_union_le c (b ∪ o)).trans
        (Nat.add_le_add_left (card_union_le b o) c.card)).trans_eq (Nat.add_assoc _ _ _).symm
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, band]
      exact Nat.add_le_add (Nat.add_le_add_right corners _) opposites

/-- Independent head and tail widths suffice for the same sparse
half-six cleaning conclusion under their own combined debit. -/
theorem regularization_list_output_average_half_six_of_asymmetric_band_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (head tail : Fin r → ℕ) (span : ℕ)
    (covered : Fin r × Fin r × Fin n × Fin n → Prop)
    (fit : ∀ pair ∈ halfSixSignedOppositeCases rows, covered pair →
      halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail pair)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixAsymmetricBandRepairDebit rows origin sign head tail span covered
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_shifted_cover_sum rows simple half positive
    (shiftedSignedCommonHalfSixPhase origin sign)
    (fun s => halfSixAsymmetricBandRepairMask rows origin sign s head tail span covered) _
    (fun s => halfSixAsymmetricBandRepairMask_is_cover rows origin sign s head tail span covered fit)
    (sum_halfSixAsymmetricBandRepairMask_card_le rows simple origin sign positive head tail span covered)
    rowSupport mass degree debit

end OnlineReachabilityPreservers
