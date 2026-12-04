import OnlineReachabilityPreservers.FullSevenPhaseDependentOrientation

/-! Only split triangles that can extend in both closing pieces can
represent a cutoff-seven bridge. Short closing spans may have no
eligible phases. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

def TriangleShiftPattern.extendedClosingPhases (t : TriangleShiftPattern I V)
    (paths : I → List V) (L : ℕ) : Finset (Fin L) :=
  let row := paths t.closing
  let x := row.idxOf t.x
  let y := row.idxOf t.y
  (t.closingPhases paths L).filter fun phase =>
    x+1 < row.length ∧ 0 < y ∧
    (x+phase.val)/L = (x+1+phase.val)/L ∧
    (y-1+phase.val)/L = (y+phase.val)/L

omit [Fintype V] in
theorem SplitCyclicTriangle.mem_extendedClosingPhases_of_extensions
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    (tri : SplitCyclicTriangle paths
      (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst))
    (extensions : tri.HasClosingExtensions) :
    offset tri.shiftPattern.closing ∈ tri.shiftPattern.extendedClosingPhases paths L := by
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered cuts
  have source : Before paths tri.closingStartPiece.fst tri.x tri.y :=
    tri.sameClosingRow.symm ▸ tri.closing
  obtain ⟨long, cross⟩ := divided_rank_ne_of_distinct_shifted_pieces indexes ordered positive offset
    tri.separated tri.sameClosingRow tri.xInStart tri.yInEnd source
  obtain ⟨⟨w, start⟩, ⟨u, finish⟩⟩ := extensions
  have startOld := contiguous.project simple start
  have finishOld := contiguous.project simple finish
  have startPhase := same_shifted_quotient_of_mem_shifted_piece indexes ordered positive offset
    start.1 start.2.1 startOld
  have finishPhase := same_shifted_quotient_of_mem_shifted_piece indexes ordered positive offset
    finish.1 finish.2.1 finishOld
  rw [tri.sameClosingRow] at long cross startOld startPhase
  simp only [shiftedTogetherPhases, ite_eq_left long, mem_filter, mem_univ, true_and] at startPhase finishPhase
  refine mem_filter.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold TriangleShiftPattern.closingPhases SplitCyclicTriangle.shiftPattern shiftedCrossingPhases
    dsimp only
    rw [ite_eq_left long]
    exact mem_filter.mpr ⟨mem_univ _, cross⟩
  · exact (Nat.succ_le_of_lt startOld.2.2).trans_lt (List.idxOf_lt_length_of_mem startOld.2.1)
  · exact Nat.zero_lt_of_lt finishOld.2.2
  · exact le_antisymm
      ((Nat.div_le_div_right (Nat.add_le_add_right (Nat.succ_le_of_lt startOld.2.2) _)).trans_eq startPhase.symm)
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_succ _) _)) |>.symm
  · exact le_antisymm (Nat.div_le_div_right (Nat.add_le_add_right (Nat.sub_le _ _) _))
      (finishPhase.symm.le.trans (Nat.div_le_div_right (Nat.add_le_add_right
        (Nat.le_sub_one_of_lt finishOld.2.2) _)))

omit [LinearOrder I] [Fintype I] [Fintype V] in
/-- The cut must cross the comparison after discarding its two endpoint gaps. -/
theorem TriangleShiftPattern.extendedClosingPhases_card_le (t : TriangleShiftPattern I V)
    (paths : I → List V) {L : ℕ} (positive : 0 < L)
    (ordered : (paths t.closing).idxOf t.x ≤ (paths t.closing).idxOf t.y) :
    (t.extendedClosingPhases paths L).card ≤
      min L ((paths t.closing).idxOf t.y - (paths t.closing).idxOf t.x - 2) := by
  let row := paths t.closing
  let x := row.idxOf t.x
  let y := row.idxOf t.y
  by_cases room : x+1 ≤ y-1
  · have inside : t.extendedClosingPhases paths L ⊆ shiftedCrossingPhases L row.length (x+1) (y-1) := by
      intro phase member
      obtain ⟨cross, _, _, start, finish⟩ := mem_filter.mp member
      change phase ∈ shiftedCrossingPhases L row.length x y at cross
      have long : L < row.length := by
        by_contra short
        simp [shiftedCrossingPhases, short] at cross
      rw [shiftedCrossingPhases, ite_eq_left long] at cross ⊢
      exact mem_filter.mpr ⟨mem_univ _, start ▸ finish ▸ (mem_filter.mp cross).2⟩
    refine (card_le_card inside).trans ?_
    rw [shiftedCrossingPhases_card positive room]
    have rankDiff : y-1-(x+1) = y-x-2 := by omega
    rw [rankDiff]
    split <;> simp [x, y, row]
  · have none : t.extendedClosingPhases paths L = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro phase member
      obtain ⟨cross, _, positiveY, start, finish⟩ := mem_filter.mp member
      change phase ∈ shiftedCrossingPhases L row.length x y at cross
      have long : L < row.length := by
        by_contra short
        simp [shiftedCrossingPhases, short] at cross
      rw [shiftedCrossingPhases, ite_eq_left long] at cross
      apply (mem_filter.mp cross).2
      have elseForward : (y-1+phase.val)/L ≤ (x+1+phase.val)/L :=
        Nat.div_le_div_right (Nat.add_le_add_right (by omega) _)
      have elseBackward : (x+phase.val)/L ≤ (y+phase.val)/L :=
        Nat.div_le_div_right (Nat.add_le_add_right ordered _)
      exact le_antisymm elseBackward (finish.symm.le.trans (elseForward.trans start.symm.le))
    rw [none, card_empty]
    exact Nat.zero_le _

noncomputable def phaseSelectedOriginalCells {L : ℕ} (cover : I → Fin L → Finset V)
    (offset : I → Fin L) : Finset (I × V) :=
  univ.filter fun cell => cell.2 ∈ cover cell.1 (offset cell.1)

theorem exists_shifted_offsets_with_phase_selected_cells {L : ℕ} (positive : 0 < L)
    (enough : 3 ≤ Fintype.card I) (length : I → ℕ) (cutWeight cellWeight : ℕ)
    (cover : I → Fin L → Finset V) :
    ∃ offset : I → Fin L,
      L^3*(cutWeight*(shiftedRankCuts length offset).card +
        cellWeight*(phaseSelectedOriginalCells cover offset).card) ≤
        L^2*(cutWeight*(∑ i, if L < length i then length i-1 else 0) +
          cellWeight*(∑ i, ∑ phase, (cover i phase).card)) := by
  classical
  let cap (cell : I × V) (phase : Fin L) := if cell.2 ∈ cover cell.1 phase then L^2 else 0
  have bounded (cell : I × V) (phase : Fin L) :
      ((univ : Finset (I → Fin L)).filter (fun offset => offset cell.1 = phase ∧
        cell ∈ phaseSelectedOriginalCells cover offset)).card ≤ L^(Fintype.card I-3)*cap cell phase := by
    by_cases bought : cell.2 ∈ cover cell.1 phase
    · have same : (univ.filter fun offset => offset cell.1 = phase ∧
          cell ∈ phaseSelectedOriginalCells cover offset) =
          (univ : Finset (I → Fin L)).filter (fun offset => offset cell.1 ∈ ({phase} : Finset (Fin L))) := by
        ext offset
        simp +contextual [phaseSelectedOriginalCells, bought]
      rw [same, shifted_offsets_single_row_card, card_singleton, Nat.mul_one]
      simp only [cap, ite_eq_left bought, ← pow_add]
      exact (congrArg (L ^ ·) (by omega)).le
    · have none : (univ.filter fun offset => offset cell.1 = phase ∧
          cell ∈ phaseSelectedOriginalCells cover offset) = (∅ : Finset (I → Fin L)) := by
        ext offset
        simp +contextual [phaseSelectedOriginalCells, bought]
      rw [none, card_empty]
      exact Nat.zero_le _
  obtain ⟨offset, score⟩ := exists_shifted_offsets_with_conditional_caps positive enough
    length cutWeight cellWeight (phaseSelectedOriginalCells cover) Prod.fst cap bounded
  refine ⟨offset, score.trans_eq ?_⟩
  have sumCap : (∑ cell : I × V, ∑ phase, cap cell phase) =
      L^2*(∑ i, ∑ phase, (cover i phase).card) := by
    rw [Fintype.sum_prod_type]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro phase _
    unfold cap
    rw [← sum_filter]
    simp [Nat.mul_comm]
  rw [sumCap]
  ring

/-- Endpoint covers need only meet comparisons with geometrically possible
closing extensions. The legs are tested against their original rank phases. -/
def CoversExtendedClosingPhases (paths : I → List V) (initial : Finset (I × V))
    {L : ℕ} (cover : I → Fin L → Finset V) : Prop :=
  ∀ t ∈ survivingTriangleShiftPatterns paths initial, ∀ phase ∈ t.extendedClosingPhases paths L,
    (t.firstPhases paths L).Nonempty → (t.secondPhases paths L).Nonempty →
    t.x ∈ cover t.closing phase ∨ t.y ∈ cover t.closing phase

theorem phase_selected_cells_cover_if {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L)
    (offset : I → Fin L) (initial : Finset (I × V))
    (cover : I → Fin L → Finset V)
    (tri : SplitCyclicTriangle paths
      (packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)) (·.fst))
    (hits : let t := tri.shiftPattern; let phase := offset t.closing
      t ∈ survivingTriangleShiftPatterns paths initial →
      phase ∈ t.closingPhases paths L →
      (t.firstPhases paths L).Nonempty → (t.secondPhases paths L).Nonempty →
      t.x ∈ cover t.closing phase ∨ t.y ∈ cover t.closing phase) :
    (tri.originalIncidences ∩ (initial ∪ phaseSelectedOriginalCells cover offset)).Nonempty := by
  classical
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered
    (shiftedRankCuts (fun i => (paths i).length) offset)
  by_cases prior : Disjoint tri.originalIncidences initial
  · let survivor := tri.retain_of_disjoint_mask contiguous simple initial prior
    have phases := survivor.to_active_shift_pattern indexes ordered simple positive offset initial
    obtain ⟨on, close, first, last⟩ := mem_filter.mp phases
    have selected := hits on close ⟨_,first⟩ ⟨_,last⟩
    rcases selected with selected | selected
    · refine ⟨(tri.closingStartPiece.fst, tri.x), mem_inter.mpr ⟨?_, mem_union_right _ ?_⟩⟩
      · simp [SplitCyclicTriangle.originalIncidences]
      · exact mem_filter.mpr ⟨mem_univ _, tri.sameClosingRow.symm ▸ selected⟩
    · refine ⟨(tri.closingEndPiece.fst, tri.y), mem_inter.mpr ⟨?_, mem_union_right _ ?_⟩⟩
      · simp [SplitCyclicTriangle.originalIncidences]
      · exact mem_filter.mpr ⟨mem_univ _, selected⟩
  · obtain ⟨cell, on⟩ := not_disjoint_iff_nonempty_inter.mp prior
    exact ⟨cell, mem_inter.mpr ⟨(mem_inter.mp on).1, mem_union_left _ (mem_inter.mp on).2⟩⟩

theorem phase_selected_cells_cover_extended_triangles {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L)
    (offset : I → Fin L) (initial : Finset (I × V))
    (cover : I → Fin L → Finset V) (hits : CoversExtendedClosingPhases paths initial cover) :
    let cuts := shiftedRankCuts (fun i => (paths i).length) offset
    let pieces := packedPathPiece indexes cuts
    ∀ tri : SplitCyclicTriangle paths pieces (·.fst), tri.HasClosingExtensions →
      (tri.originalIncidences ∩ (initial ∪ phaseSelectedOriginalCells cover offset)).Nonempty := by
  dsimp only
  intro tri extensions
  have close := tri.mem_extendedClosingPhases_of_extensions indexes ordered simple positive offset extensions
  exact phase_selected_cells_cover_if indexes ordered simple positive offset initial cover tri
    (fun on _ first last => hits tri.shiftPattern on _ close first last)

theorem regularization_list_frozen_full_seven_of_extended_phase_covers {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (cover : Fin p → Fin (4*(∑ i, (paths i).length)/p) → Finset (Fin n))
    (hits : CoversExtendedClosingPhases paths initial cover)
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+(∑ i, ∑ phase, (cover i phase).card)) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_weighted_extended_triangle_phase_budget paths simple
    (@unique) free hn hp dense long initial (fun L => L^2 * ∑ i, ∑ phase, (cover i phase).card)
    ?_ ?_
  · dsimp only
    intro positive enough
    obtain ⟨offset, pay⟩ := exists_shifted_offsets_with_phase_selected_cells positive enough
      (fun i => (paths i).length) (62*(∑ i, (paths i).length)) (117*p) cover
    refine ⟨offset, phaseSelectedOriginalCells cover offset,
      phase_selected_cells_cover_extended_triangles (originalPackedPathRanksOfUnique paths simple (@unique))
        (fun _ _ => rfl) simple positive offset initial cover hits,
      pay.trans_eq ?_⟩
    ring
  · dsimp only
    intro denseCase
    convert Nat.mul_le_mul_left ((4*(∑ i, (paths i).length)/p)^2) (budget denseCase) using 1 <;> ring

end OnlineReachabilityPreservers
