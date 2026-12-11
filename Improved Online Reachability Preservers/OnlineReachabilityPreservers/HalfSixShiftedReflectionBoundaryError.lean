import OnlineReachabilityPreservers.HalfSixShiftedReflectionPairCounts

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- With endpoints within distance T, a boundary crossed only by the
first comparison lies within T of one of its endpoints. -/
theorem shifted_crossing_only_implies_boundary_error {L a b c d T : ℕ}
    (positive : 0 < L) (ordered : a ≤ b) (cross : a / L ≠ b / L)
    (same : c / L = d / L) (leftError : c ≤ a + T) (rightError : b ≤ d + T) :
    L - a % L ≤ T ∨ b % L < T := by
  have quotient : a / L < b / L := (Nat.div_le_div_right ordered).lt_of_ne cross
  let cut := L * (a / L + 1)
  have cutLe : cut ≤ L * (b / L) := Nat.mul_le_mul_left L (Nat.succ_le_of_lt quotient)
  have divisionA := Nat.mod_add_div a L
  have divisionB := Nat.mod_add_div b L
  have afterA : a < cut := by
    dsimp [cut]
    rw [Nat.mul_add, Nat.mul_one]
    have fit := Nat.mod_lt a positive
    omega
  by_cases past : cut ≤ c
  · left
    unfold cut at past
    rw [Nat.mul_add, Nat.mul_one] at past
    omega
  · have beforeD : d < cut := by
      by_contra! reaches
      have after : a / L + 1 ≤ d / L := (Nat.le_div_iff_mul_le positive).mpr (by
        simpa only [cut, Nat.mul_comm] using reaches)
      have ahead : a / L + 1 ≤ c / L := same ▸ after
      have start := Nat.mul_le_mul_left L ahead
      have divisionC := Nat.mod_add_div c L
      exact past (show cut ≤ c by omega)
    right
    omega

/-- The boundary error persists if the comparison on the other row
is reflected about the last rank before a block boundary. -/
private theorem shifted_crossing_only_implies_reflected_boundary_error_of_room {L a b c d h T : ℕ}
    (positive : 0 < L) (ordered : a ≤ b) (reverse : c ≤ d) (after : d ≤ h)
    (aligned : h % L = L - 1) (cross : a / L ≠ b / L) (survives : c / L = d / L)
    (leftError : h ≤ a + d + T) (rightError : b + c ≤ h + T) :
    L - a % L ≤ T ∨ b % L < T := by
  have reflect : (h - d) / L = (h - c) / L := by
    have first : h - d + d = h := Nat.sub_add_cancel after
    have second : h - c + c = h := Nat.sub_add_cancel (reverse.trans after)
    exact (shiftedQuotients_eq_iff_of_reflected_ranks positive (first.trans second.symm)
      (by simpa only [first] using aligned)).mpr survives
  exact shifted_crossing_only_implies_boundary_error positive ordered cross reflect (by omega) (by omega)



/-- Reflection can be measured about any congruent boundary rank.
A whole-block translation supplies room when the rank is small. -/
theorem shifted_crossing_only_implies_reflected_boundary_error {L a b c d h T : ℕ}
    (positive : 0 < L) (ordered : a ≤ b) (reverse : c ≤ d) (aligned : h % L = L - 1)
    (cross : a / L ≠ b / L) (survives : c / L = d / L)
    (leftError : h ≤ a + d + T) (rightError : b + c ≤ h + T) :
    L - a % L ≤ T ∨ b % L < T := by
  let padding := L * (d + 1)
  have roomy : d ≤ h + padding := by
    have big := Nat.mul_le_mul_right (d + 1) positive
    dsimp only [padding]
    omega
  have shiftedRank : (a + padding) / L ≠ (b + padding) / L := by
    dsimp only [padding]
    rw [Nat.add_mul_div_left _ _ positive, Nat.add_mul_div_left _ _ positive]
    omega
  have modulus : (h + padding) % L = L - 1 := by simpa only [padding, Nat.add_mul_mod_self_left] using aligned
  have bound := shifted_crossing_only_implies_reflected_boundary_error_of_room positive
    (Nat.add_le_add_right ordered padding) reverse roomy modulus shiftedRank survives
    (by omega : h + padding ≤ a + padding + d + T)
    (by omega : b + padding + c ≤ h + padding + T)
  simpa only [padding, Nat.add_mul_mod_self_left] using bound

private theorem shifted_wrap_block_eq {L a b o : ℕ} (positive : 0 < L) :
    (a + o % L) / L = (b + o % L) / L ↔ (a + o) / L = (b + o) / L := by
  have unwrap (x : ℕ) : x + o = x + o % L + L * (o / L) := by
    have split := Nat.mod_add_div o L
    omega
  rw [unwrap a, unwrap b, Nat.add_mul_div_left _ _ positive, Nat.add_mul_div_left _ _ positive]
  omega

/-- Reflected rank errors measured at the fixed origins persist
through the signed cycle. Any surviving reverse across an
unmatched cut then has a crossing endpoint in the error band. -/
theorem signed_crossing_only_implies_reflected_boundary_error {r L a b c d h T : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (i j : Fin r)
    (different : sign i ≠ sign j) (ordered : a ≤ b) (reverse : c ≤ d)
    (aligned : h % L = L - 1)
    (leftError : h ≤ a + (origin i).val + (d + (origin j).val) + T)
    (rightError : b + (origin i).val + (c + (origin j).val) ≤ h + T)
    (cross : let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (a + (phase i).val) / L ≠ (b + (phase i).val) / L)
    (survives : let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (c + (phase j).val) / L = (d + (phase j).val) / L) :
    let phase := shiftedSignedCommonHalfSixPhase origin sign s
    L - (a + (phase i).val) % L ≤ T ∨ (b + (phase i).val) % L < T := by
  let move k := if sign k then s.val else L - s.val
  let o k := (origin k).val + move k
  have positive := Nat.zero_lt_of_lt s.isLt
  have total : move i + move j = L := by
    have fit := s.isLt
    cases hi : sign i <;> cases hj : sign j <;> simp [hi, hj, move] at different ⊢
  have addUnwrapped : ∀ k x, (x + (shiftedSignedCommonHalfSixPhase origin sign s k).val) % L =
      (x + o k) % L := fun k x => Nat.add_mod_mod x (o k) L
  have cross' : (a + o i) / L ≠ (b + o i) / L :=
    (not_congr (shifted_wrap_block_eq positive)).mp cross
  have survives' : (c + o j) / L = (d + o j) / L :=
    (shifted_wrap_block_eq positive).mp survives
  have left : h + L ≤ a + o i + (d + o j) + T := by dsimp only [o]; omega
  have right : b + o i + (c + o j) ≤ h + L + T := by dsimp only [o]; omega
  dsimp only
  rw [addUnwrapped, addUnwrapped]
  exact shifted_crossing_only_implies_reflected_boundary_error positive
    (Nat.add_le_add_right ordered _) (Nat.add_le_add_right reverse _)
    (by rw [Nat.add_mod_right, aligned]) cross' survives' left right


/-- Mark occupied incidences near either side of a block cut. -/
noncomputable def halfSixTwoSidedBoundaryBand {n r L : ℕ} (rows : Fin r → List (Fin n))
    (offset : Fin r → Fin L) (T : ℕ) : Finset (Fin r × Fin n) :=
  (pieceIncidences rows univ).filter fun cell =>
    let residue := ((rows cell.1).idxOf cell.2 + (offset cell.1).val) % L
    residue < T ∨ L - residue ≤ T


/-- Each pair of opposite comparisons has opposite signs and a
reflected sum with the prescribed one-sided endpoint errors. -/
def HalfSixBoundedReflectionError {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T : ℕ) : Prop :=
  ∀ i j x y, i ≠ j → Before rows i x y → Before rows j y x →
    sign i ≠ sign j ∧ ∃ h : ℕ, h % L = L - 1 ∧
      h ≤ (rows i).idxOf x + (origin i).val + ((rows j).idxOf x + (origin j).val) + T ∧
      (rows i).idxOf y + (origin i).val + ((rows j).idxOf y + (origin j).val) ≤ h + T

/-- A two-sided band covers reversals with bounded reflected rank
error. A separate short-corner band covers the protected corners. -/
theorem halfSixJointPhaseCover_of_signed_bounded_reflection_error {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L)
    (T span : ℕ)
    (reflected : HalfSixBoundedReflectionError rows origin sign T)
    (short : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y - (rows i).idxOf x ≤ span) :
    let phase := shiftedSignedCommonHalfSixPhase origin sign s
    HalfSixJointPhaseCover rows phase
      (halfSixTwoSidedBoundaryBand rows phase T ∪ halfSixShiftedBoundarySeed rows phase span) := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign s
  have positive := Nat.zero_lt_of_lt s.isLt
  refine ⟨union_subset (filter_subset _ _) (filter_subset _ _), ?_, ?_⟩
  · intro i j x y apart forward reverse cross survives
    obtain ⟨different, h, aligned, left, right⟩ := reflected i j x y apart forward reverse
    have nearby := signed_crossing_only_implies_reflected_boundary_error origin sign s i j different
      forward.2.2.le reverse.2.2.le aligned left right cross survives
    rcases nearby with nearX | nearY
    · exact Or.inl (mem_union_left _ (mem_filter.mpr
        ⟨mem_pieceIncidences.mpr ⟨mem_univ _, forward.1⟩, Or.inr nearX⟩))
    · exact Or.inr (Or.inl (mem_union_left _ (mem_filter.mpr
        ⟨mem_pieceIncidences.mpr ⟨mem_univ _, forward.2.1⟩, Or.inl nearY⟩)))
  · intro i x y role cross
    exact Or.inr (mem_union_right _ (mem_halfSixShiftedBoundarySeed_of_short_crossing rows phase span
      positive role.before cross (short i x y role)))


def halfSixTwoSidedBoundaryResidues (L T : ℕ) : Finset ℕ :=
  range (min L T) ∪ Ico (L - T) L

private theorem mem_twoSidedResidues {L T residue : ℕ} :
    residue ∈ halfSixTwoSidedBoundaryResidues L T ↔ residue < L ∧ (residue < T ∨ L - residue ≤ T) := by
  simp only [halfSixTwoSidedBoundaryResidues, mem_union, mem_range, mem_Ico, lt_min_iff]
  omega

/-- The two-sided band occupies exactly twice its width until
the two bands meet and cover every residue. -/
theorem card_twoSidedBoundaryResidues (L T : ℕ) :
    (halfSixTwoSidedBoundaryResidues L T).card = min L (2 * T) := by
  by_cases wide : L ≤ 2 * T
  · have all : halfSixTwoSidedBoundaryResidues L T = range L := by
      ext r
      rw [mem_twoSidedResidues, mem_range]
      omega
    rw [all, card_range, min_eq_left wide]
  · have small : T ≤ L := by omega
    unfold halfSixTwoSidedBoundaryResidues
    rw [min_eq_right small, card_union_of_disjoint, card_range, Nat.card_Ico, min_eq_right (by omega)]
    · omega
    · apply Finset.disjoint_left.mpr
      intro r left right
      have first := mem_range.mp left
      have second := (mem_Ico.mp right).1
      omega


/-- Varying one signed phase visits all offsets once on each row. -/
theorem shiftedSignedCommonHalfSixPhase_row_injective {r L : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i : Fin r) :
    Function.Injective (fun s => shiftedSignedCommonHalfSixPhase origin sign s i) := by
  intro s t same
  apply Fin.ext
  have sFit := s.isLt
  have tFit := t.isLt
  let move (v : Fin L) := if sign i then v.val else L - v.val
  have sums : (origin i).val + move s ≡ (origin i).val + move t [MOD L] := congrArg Fin.val same
  have reduced : (move s) % L = (move t) % L := Nat.ModEq.add_left_cancel' _ sums
  cases row : sign i
  · simp only [move, row, Bool.false_eq_true, ite_false] at reduced
    by_cases sZero : s.val = 0
    · by_cases tZero : t.val = 0
      · omega
      · rw [sZero, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (show L - t.val < L by omega)] at reduced
        omega
    · by_cases tZero : t.val = 0
      · rw [tZero, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (show L - s.val < L by omega)] at reduced
        omega
      · rw [Nat.mod_eq_of_lt (show L - s.val < L by omega),
          Nat.mod_eq_of_lt (show L - t.val < L by omega)] at reduced
        omega
  · simpa only [move, row, ite_true, Nat.mod_eq_of_lt sFit, Nat.mod_eq_of_lt tFit] using reduced

/-- Each occupied incidence is in the two-sided band in exactly the
clipped number of phases, regardless of its row sign. -/
theorem card_halfSixSignedTwoSidedBoundaryPhases {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L) (T : ℕ) {cell : Fin r × Fin n}
    (occupied : cell ∈ pieceIncidences rows univ) :
    (univ.filter fun s : Fin L =>
      cell ∈ halfSixTwoSidedBoundaryBand rows (shiftedSignedCommonHalfSixPhase origin sign s) T).card =
        min L (2 * T) := by
  let rank := (rows cell.1).idxOf cell.2
  let residue (s : Fin L) : Fin L :=
    ⟨(rank + (shiftedSignedCommonHalfSixPhase origin sign s cell.1).val) % L, Nat.mod_lt _ positive⟩
  have one : Function.Injective residue := by
    intro a b same
    apply shiftedSignedCommonHalfSixPhase_row_injective origin sign cell.1
    apply Fin.ext
    have eq : rank + (shiftedSignedCommonHalfSixPhase origin sign a cell.1).val ≡
        rank + (shiftedSignedCommonHalfSixPhase origin sign b cell.1).val [MOD L] := congrArg Fin.val same
    have reduced := Nat.ModEq.add_left_cancel' rank eq
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (shiftedSignedCommonHalfSixPhase origin sign a cell.1).isLt,
      Nat.mod_eq_of_lt (shiftedSignedCommonHalfSixPhase origin sign b cell.1).isLt] using reduced
  have onto := Finite.surjective_of_injective one
  have hits (s : Fin L) :
      cell ∈ halfSixTwoSidedBoundaryBand rows (shiftedSignedCommonHalfSixPhase origin sign s) T ↔
        (residue s).val ∈ halfSixTwoSidedBoundaryResidues L T := by
    rw [halfSixTwoSidedBoundaryBand, mem_filter, mem_twoSidedResidues]
    change (cell ∈ pieceIncidences rows univ ∧
      ((residue s).val < T ∨ L - (residue s).val ≤ T)) ↔
        (residue s).val < L ∧ ((residue s).val < T ∨ L - (residue s).val ≤ T)
    simp only [occupied, (residue s).isLt, true_and]
  rw [← card_twoSidedBoundaryResidues]
  refine card_bij (fun s _ => (residue s).val) ?_ ?_ ?_
  · exact fun s on => (hits s).mp (mem_filter.mp on).2
  · exact fun a _ b _ same => one (Fin.ext same)
  · intro k on
    obtain ⟨s, eq⟩ := onto ⟨k, ((mem_twoSidedResidues.mp on).1)⟩
    have rankEq : (residue s).val = k := congrArg Fin.val eq
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, (hits s).mpr (rankEq.symm ▸ on)⟩, rankEq⟩


/-- Exact total number of two-sided boundary erasures across the
signed cycle on simple rows. -/
theorem sum_halfSixSignedTwoSidedBoundaryBand_card {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (positive : 0 < L) (T : ℕ) :
    (∑ s : Fin L, (halfSixTwoSidedBoundaryBand rows (shiftedSignedCommonHalfSixPhase origin sign s) T).card) =
      min L (2 * T) * (∑ i, (rows i).length) := by
  let occupied := pieceIncidences rows univ
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let marked (s : Fin L) (cell : Fin r × Fin n) := cell ∈ halfSixTwoSidedBoundaryBand rows (phase s) T
  have filterEq (s : Fin L) : occupied.filter (marked s) = halfSixTwoSidedBoundaryBand rows (phase s) T := by
    ext cell
    simp only [mem_filter, marked]
    exact and_iff_right_of_imp (fun on => filter_subset _ _ on)
  calc
    _ = ∑ s : Fin L, (occupied.filter (marked s)).card :=
      sum_congr rfl fun s _ => (congrArg Finset.card (filterEq s)).symm
    _ = ∑ cell ∈ occupied, (univ.filter fun s : Fin L => marked s cell).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = ∑ _ ∈ occupied, min L (2 * T) := sum_congr rfl fun _ on =>
      card_halfSixSignedTwoSidedBoundaryPhases rows origin sign positive T on
    _ = _ := by simp [occupied, pieceIncidences_card simple, Nat.mul_comm]

/-- Bounded reflected rank error spends at most a two-sided band
per row. Add the exact short-corner band budget to clean the
shifted simple system within the sparse row and support budgets. -/
theorem regularization_list_output_average_half_six_of_signed_reflection_error
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ)
    (reflected : HalfSixBoundedReflectionError rows origin sign T)
    (short : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y - (rows i).idxOf x ≤ span)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := min L (2 * T) * M + ∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let phase := shiftedSignedCommonHalfSixPhase origin sign
  let masks s := halfSixTwoSidedBoundaryBand rows (phase s) T ∪ halfSixShiftedBoundarySeed rows (phase s) span
  refine regularization_list_output_average_half_six_of_shifted_cover_sum rows simple half positive
    phase masks _ (fun s => halfSixJointPhaseCover_of_signed_bounded_reflection_error rows origin sign s
      T span reflected short) ?_ rowSupport mass degree debit
  calc
    _ ≤ ∑ s : Fin L, ((halfSixTwoSidedBoundaryBand rows (phase s) T).card +
        (halfSixShiftedBoundarySeed rows (phase s) span).card) := sum_le_sum fun s _ => card_union_le _ _
    _ = _ := by
      rw [sum_add_distrib, sum_halfSixSignedTwoSidedBoundaryBand_card rows simple origin sign positive T,
        sum_halfSixSignedBoundarySeed_card_eq_common,
        sum_halfSixShiftedBoundarySeed_card_eq_row_lengths rows simple origin positive span]


/-- On an acyclic opposite row graph, reflected rank sums within
a uniform error of one center per pair give compatible signed
origins for the two-sided band at every positive width. -/
theorem exists_halfSixBoundedReflectionError_of_acyclic {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) (T : ℕ)
    (acyclic : (halfSixOppositeComparisonGraph rows).IsAcyclic)
    (near : ∀ i j, i ≠ j → HalfSixOppositeRows rows i j → ∃ h : ℕ, ∀ x,
      x ∈ rows i → x ∈ rows j →
      h ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
      (rows i).idxOf x + (rows j).idxOf x ≤ h + T) :
    ∃ origin : Fin r → Fin L, ∃ sign : Fin r → Bool, HalfSixBoundedReflectionError rows origin sign T := by
  classical
  let G := halfSixOppositeComparisonGraph rows
  obtain ⟨order, unique⟩ := exists_neighbor_order_of_acyclic G acyclic
  let edge (i j : Fin r) := G.Adj (order i) (order j)
  let center (i j : Fin r) := if adjacent : edge i j then
    (near (order i) (order j) adjacent.1 adjacent.2).choose else 0
  let target (i j : Fin r) : Fin L :=
    ⟨(L - 1 + L - (center i j) % L) % L, Nat.mod_lt _ positive⟩
  obtain ⟨origin, sign, assigned⟩ := exists_signed_origins_of_unique_earlier_neighbor
    positive edge target unique
  have earlier (i j : Fin r) (lt : i < j) (on : edge i j) :
      sign i ≠ sign j ∧ ∃ h : ℕ, h % L = L - 1 ∧
        ∀ x, x ∈ rows (order i) → x ∈ rows (order j) →
          h ≤ (rows (order i)).idxOf x + (origin i).val +
            ((rows (order j)).idxOf x + (origin j).val) + T ∧
          (rows (order i)).idxOf x + (origin i).val + ((rows (order j)).idxOf x + (origin j).val) ≤ h + T := by
    obtain ⟨color, modular⟩ := assigned i j lt on
    let h := center i j + ((origin i).val + (origin j).val)
    refine ⟨color, h, ?_, ?_⟩
    · dsimp only [h]
      rw [← Nat.mod_add_mod, ← Nat.add_mod_mod, modular]
      dsimp only [target]
      rw [Nat.add_mod_mod]
      have fit := Nat.mod_lt (center i j) positive
      rw [show (center i j) % L + (L - 1 + L - (center i j) % L) = (L - 1) + L by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show L - 1 < L by omega)]
    · intro x first second
      have ranks : center i j ≤ (rows (order i)).idxOf x + (rows (order j)).idxOf x + T ∧
          (rows (order i)).idxOf x + (rows (order j)).idxOf x ≤ center i j + T := by
        simpa only [center, dite_eq_left on] using
          (near (order i) (order j) on.1 on.2).choose_spec x first second
      dsimp only [h]
      omega
  refine ⟨origin ∘ order.symm, sign ∘ order.symm, ?_⟩
  intro i j x y apart forward reverse
  have notSame : order.symm i ≠ order.symm j := order.symm.injective.ne apart
  rcases lt_or_gt_of_ne notSame with ordered | ordered
  · have on : edge (order.symm i) (order.symm j) := by
      unfold edge G
      rw [order.apply_symm_apply, order.apply_symm_apply]
      exact ⟨apart, x, y, forward, reverse⟩
    obtain ⟨color, h, aligned, bounds⟩ := earlier _ _ ordered on
    rw [order.apply_symm_apply, order.apply_symm_apply] at bounds
    exact ⟨color, h, aligned, (bounds x forward.1 reverse.2.1).1,
      (bounds y forward.2.1 reverse.1).2⟩
  · have on : edge (order.symm j) (order.symm i) := by
      unfold edge G
      rw [order.apply_symm_apply, order.apply_symm_apply]
      exact ⟨apart.symm, y, x, reverse, forward⟩
    obtain ⟨color, h, aligned, bounds⟩ := earlier _ _ ordered on
    rw [order.apply_symm_apply, order.apply_symm_apply] at bounds
    refine ⟨color.symm, h, aligned, ?_, ?_⟩
    · simpa only [Function.comp_apply, Nat.add_comm] using (bounds x reverse.2.1 forward.1).1
    · simpa only [Function.comp_apply, Nat.add_comm] using (bounds y reverse.1 forward.2.1).2


/-- On an acyclic graph, the edgewise rank-spread bound supplies
the phases for the same short-corner and numerical cleaning
criterion. -/
theorem regularization_list_output_average_half_six_of_acyclic_reflection_error
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L) (T span : ℕ)
    (acyclic : (halfSixOppositeComparisonGraph rows).IsAcyclic)
    (near : ∀ i j, i ≠ j → HalfSixOppositeRows rows i j → ∃ h : ℕ, ∀ x,
      x ∈ rows i → x ∈ rows j →
      h ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
      (rows i).idxOf x + (rows j).idxOf x ≤ h + T)
    (short : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y - (rows i).idxOf x ≤ span)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := min L (2 * T) * M + ∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨origin, sign, reflected⟩ :=
    exists_halfSixBoundedReflectionError_of_acyclic rows positive T acyclic near
  exact regularization_list_output_average_half_six_of_signed_reflection_error rows simple half positive
    origin sign T span reflected short rowSupport mass degree debit

end OnlineReachabilityPreservers
