import OnlineReachabilityPreservers.FullSevenExtensionPhaseCovers

/-! Use surviving rank extensions when selecting cutoff-seven repairs. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

/-- Require both extension vertices to survive in their shifted closing pieces. -/
noncomputable def TriangleShiftPattern.maskedExtendedClosingPhases (t : TriangleShiftPattern I V)
    (paths : I → List V) (initial : Finset (I × V)) (L : ℕ) : Finset (Fin L) := by
  classical
  let row := paths t.closing
  let x := row.idxOf t.x
  let y := row.idxOf t.y
  exact (t.extendedClosingPhases paths L).filter fun phase =>
    (∃ w ∈ row, (t.closing,w) ∉ initial ∧ x < row.idxOf w ∧
      (x+phase.val)/L = (row.idxOf w+phase.val)/L) ∧
    (∃ u ∈ row, (t.closing,u) ∉ initial ∧ row.idxOf u < y ∧
      (row.idxOf u+phase.val)/L = (y+phase.val)/L)

omit [Fintype V] in
theorem SplitCyclicTriangle.mem_maskedExtendedClosingPhases_of_extensions
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    (initial : Finset (I × V))
    (tri : SplitCyclicTriangle paths
      (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst))
    (extensions : tri.HasClosingExtensionsOutside initial) :
    offset tri.shiftPattern.closing ∈ tri.shiftPattern.maskedExtendedClosingPhases paths initial L := by
  classical
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered cuts
  obtain ⟨⟨w,start,wKeep⟩, ⟨u,finish,uKeep⟩⟩ := extensions
  have source : Before paths tri.closingStartPiece.fst tri.x tri.y :=
    tri.sameClosingRow.symm ▸ tri.closing
  obtain ⟨long, _⟩ := divided_rank_ne_of_distinct_shifted_pieces indexes ordered positive offset
    tri.separated tri.sameClosingRow tri.xInStart tri.yInEnd source
  have startOld := contiguous.project simple start
  have finishOld := contiguous.project simple finish
  have startPhase := same_shifted_quotient_of_mem_shifted_piece indexes ordered positive offset
    start.1 start.2.1 startOld
  have finishPhase := same_shifted_quotient_of_mem_shifted_piece indexes ordered positive offset
    finish.1 finish.2.1 finishOld
  change (tri.closingStartPiece.fst, w) ∉ initial at wKeep
  rw [tri.sameClosingRow] at long startOld startPhase wKeep
  simp only [shiftedTogetherPhases, ite_eq_left long, mem_filter, mem_univ, true_and] at startPhase finishPhase
  exact mem_filter.mpr ⟨
    tri.mem_extendedClosingPhases_of_extensions indexes ordered simple positive offset ⟨⟨w,start⟩,⟨u,finish⟩⟩,
    ⟨w,startOld.2.1,wKeep,startOld.2.2,startPhase⟩,⟨u,finishOld.1,uKeep,finishOld.2.2,finishPhase⟩⟩

/-- The original positions remain fixed even when an initial deletion has
removed every possible extension in some phases. -/
def CoversMaskedExtendedClosingPhases (paths : I → List V) (initial : Finset (I × V))
    {L : ℕ} (cover : I → Fin L → Finset V) : Prop :=
  ∀ t ∈ survivingTriangleShiftPatterns paths initial, ∀ phase ∈ t.maskedExtendedClosingPhases paths initial L,
    (t.firstPhases paths L).Nonempty → (t.secondPhases paths L).Nonempty →
    t.x ∈ cover t.closing phase ∨ t.y ∈ cover t.closing phase

theorem phase_selected_cells_hit_repeats_of_masked_extension_cover {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) {L : ℕ} (positive : 0 < L)
    (offset : I → Fin L) (initial : Finset (I × V))
    (cover : I → Fin L → Finset V) (hits : CoversMaskedExtendedClosingPhases paths initial cover) :
    let cuts := shiftedRankCuts (fun i => (paths i).length) offset
    let pieces := packedPathPiece indexes cuts
    HitsSixStepRepeats paths pieces (·.fst)
      (liftOriginalIncidenceMask pieces (·.fst) (initial ∪ phaseSelectedOriginalCells cover offset)) := by
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered
    (shiftedRankCuts (fun i => (paths i).length) offset)
  refine hitsSixStepRepeats_of_cover_masked_extended_split_triangles contiguous simple (@unique)
    free initial (phaseSelectedOriginalCells cover offset) ?_
  intro tri extensions
  have close := tri.mem_maskedExtendedClosingPhases_of_extensions indexes ordered simple positive
    offset initial extensions
  exact phase_selected_cells_cover_if indexes ordered simple positive offset initial cover tri
    (fun on _ first last => hits tri.shiftPattern on _ close first last)

theorem regularization_list_frozen_full_seven_of_masked_extended_phase_covers {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (cover : Fin p → Fin (4*(∑ i, (paths i).length)/p) → Finset (Fin n))
    (hits : CoversMaskedExtendedClosingPhases paths initial cover)
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+(∑ i, ∑ phase, (cover i phase).card)) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_weighted_repeat_phase_budget paths simple
    (@unique) free hn hp dense long initial (fun L => L^2 * ∑ i, ∑ phase, (cover i phase).card)
    ?_ ?_
  · dsimp only
    intro positive enough
    obtain ⟨offset, pay⟩ := exists_shifted_offsets_with_phase_selected_cells positive enough
      (fun i => (paths i).length) (62*(∑ i, (paths i).length)) (117*p) cover
    refine ⟨offset, phaseSelectedOriginalCells cover offset,
      phase_selected_cells_hit_repeats_of_masked_extension_cover
        (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) simple (@unique)
        free positive offset initial cover hits,
      pay.trans_eq ?_⟩
    ring
  · dsimp only
    intro denseCase
    convert Nat.mul_le_mul_left ((4*(∑ i, (paths i).length)/p)^2) (budget denseCase) using 1 <;> ring

end OnlineReachabilityPreservers
