import OnlineReachabilityPreservers.FullSevenRetainedWalk
import OnlineReachabilityPreservers.SynchronizedFullReturnErasure

/-! Apply the exact cutoff-seven repair test with arbitrary consecutive cuts. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem index_filter_eq_interval_of_mono {V : Type*} [DecidableEq V]
    (row : List V) (tag : V → ℕ) (level : ℕ)
    (mono : ∀ ⦃x y⦄, x ∈ row → y ∈ row → row.idxOf x ≤ row.idxOf y → tag x ≤ tag y) :
    ∃ lo hi, (row.filter fun x => decide (tag x = level)) = listIndexInterval row lo hi := by
  let positions := (row.toFinset.filter fun x => tag x = level).image row.idxOf
  by_cases present : positions.Nonempty
  · let lo := positions.min' present
    let hi := positions.max' present
    obtain ⟨left, leftIn, leftRank⟩ := mem_image.mp (positions.min'_mem present)
    obtain ⟨right, rightIn, rightRank⟩ := mem_image.mp (positions.max'_mem present)
    obtain ⟨leftOn, leftTag⟩ := mem_filter.mp leftIn
    obtain ⟨rightOn, rightTag⟩ := mem_filter.mp rightIn
    refine ⟨lo, hi, ?_⟩
    unfold listIndexInterval
    apply List.filter_congr
    intro x on
    congr 1
    apply propext
    constructor
    · intro label
      have position : row.idxOf x ∈ positions :=
        mem_image.mpr ⟨x, mem_filter.mpr ⟨List.mem_toFinset.mpr on, label⟩, rfl⟩
      exact ⟨positions.min'_le _ position, positions.le_max' _ position⟩
    · rintro ⟨loFit, hiFit⟩
      have one := mono (List.mem_toFinset.mp leftOn) on (leftRank ▸ loFit)
      have two := mono on (List.mem_toFinset.mp rightOn) (rightRank ▸ hiFit)
      omega
  · refine ⟨1, 0, ?_⟩
    unfold listIndexInterval
    apply List.filter_congr
    intro x on
    congr 1
    apply propext
    constructor
    · intro tagEq
      exact (present ⟨row.idxOf x, mem_image.mpr
        ⟨x, mem_filter.mpr ⟨List.mem_toFinset.mpr on, tagEq⟩, rfl⟩⟩).elim
    · omega

section Packed

variable {I V : Type*} [LinearOrder I] [DecidableEq V]

/-- With unique intersections there is no opposite pair to pack,
so the original position order is already an admissible rank. -/
def originalPackedPathRanksOfUnique (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) : PackedPathRanks paths := by
  refine ⟨fun i => pathPositions (paths i) (simple i), ?_⟩
  intro a b x y opposite
  have same := unique opposite.1 opposite.2.1.1 opposite.2.2.1.2.1 opposite.2.1.2.1 opposite.2.2.1.1
  exact (listBefore_ne opposite.2.1 same).elim

/-- Arbitrary prescribed cuts in the original position order yield
disjoint consecutive pieces. This allows different widths on each row. -/
theorem packedPathPiece_disjointContiguousPieces_of_original_ranks
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (order : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (cuts : Finset (PackedBoundary paths)) :
    DisjointContiguousPieces paths (packedPathPiece indexes cuts) (·.fst) := by
  refine ⟨?_, ?_⟩
  · intro j
    apply index_filter_eq_interval_of_mono
    intro x y xOn yOn le
    rw [packedPathBlock_mem indexes cuts xOn, packedPathBlock_mem indexes cuts yOn]
    apply rankBlock_mono
    change (indexes.rank j.fst ⟨x, xOn⟩).val ≤ (indexes.rank j.fst ⟨y, yOn⟩).val
    simpa only [order] using le
  · intro j k x ne same one two
    exact ne (packedPathPiece_disjoint indexes cuts same one two)

/-- The exact finite-mask criterion gives the original-average cleaning
conclusion for consecutive cuts with a feasible repair. -/
theorem regularization_list_frozen_full_seven_of_six_step_hit_mask {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card ≤ 16*p)
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (deleted : Finset (PackedBlockIndex cuts × Fin n))
    (hits : HitsSixStepRepeats paths (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts)
      (·.fst) deleted)
    (budget : (pieceIncidences (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts)
      univ ∩ deleted).card ≤ (∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have enough : 8*n ≤ M := by
    have largest := Nat.le_max_left n p
    omega
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes (fun _ _ => rfl) cuts
  have safe := (fullSeven_erase_contiguous_pieces_iff_hits_six_step_repeats
    contiguous simple (@unique) free deleted).mpr hits
  exact regularization_list_frozen_full_of_repaired_packed_pieces paths simple hn hp enough long
    indexes cuts cutCount width deleted safe budget

/-- The same sufficient budget gives distinct nonempty output at
the original averages for a literal family of input paths. -/
theorem regularization_literal_frozen_full_seven_of_six_step_hit_mask {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (cuts : Finset (PackedBoundary paths)) (cutCount : 31*cuts.card ≤ 16*p)
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (deleted : Finset (PackedBlockIndex cuts × Fin n))
    (hits : HitsSixStepRepeats paths (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts)
      (·.fst) deleted)
    (budget : (pieceIncidences (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts)
      univ ∩ deleted).card ≤ (∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_six_step_hit_mask paths simple (@unique) free hn hp dense long
        cuts cutCount width deleted hits budget

/-- An exact cutoff-seven mask for ordinary original-width cuts can
cost up to one third of the initial mass. -/
theorem regularization_list_frozen_full_seven_of_base_cut_hit_mask_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (repair :
      let M := ∑ i, (paths i).length
      let cuts := baseRankCuts (fun i => (paths i).length) (4*M/p)
      let pieces := packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts
      8*max n p < M → ∃ deleted : Finset (PackedBlockIndex cuts × Fin n),
        HitsSixStepRepeats paths pieces (·.fst) deleted ∧
        (pieceIncidences pieces univ ∩ deleted).card ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have high := Nat.lt_of_not_ge low
  have enoughN : 8*n ≤ M := by
    have larger := le_max_left n p
    omega
  have enoughP : 8*p ≤ M := by
    have larger := le_max_right n p
    omega
  let L := 4*M/p
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  let cuts := baseRankCuts (fun i => (paths i).length) L
  have positive : 0<L := (four_average_width hp long).1
  have bound : cuts.card ≤ M/L := baseRankCuts_card (fun i => (paths i).length) positive
  have cutCount := (Nat.mul_le_mul_left 31 bound).trans (large_average_width_budget hp enoughP)
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes
    (fun _ _ => rfl) cuts
  obtain ⟨deleted, hits, budget⟩ := repair high
  have safe := (fullSeven_erase_contiguous_pieces_iff_hits_six_step_repeats
    contiguous simple (@unique) free deleted).mpr hits
  exact regularization_list_frozen_full_of_repaired_pieces_third_budget paths simple hn hp
    enoughN long indexes cuts cutCount
    (fun j => packedPathPiece_length simple _ cuts j positive (Subset.rfl)) deleted safe budget

/-- The ordinary-cut one-third budget also gives a distinct nonempty
witness at the starting averages. -/
theorem regularization_literal_frozen_full_seven_of_base_cut_hit_mask_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (repair :
      let M := ∑ i, (paths i).length
      let cuts := baseRankCuts (fun i => (paths i).length) (4*M/p)
      let pieces := packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts
      8*max n p < M → ∃ deleted : Finset (PackedBlockIndex cuts × Fin n),
        HitsSixStepRepeats paths pieces (·.fst) deleted ∧
        (pieceIncidences pieces univ ∩ deleted).card ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_base_cut_hit_mask_third_budget
        paths simple (@unique) free hn hp dense long repair

end Packed
end OnlineReachabilityPreservers
