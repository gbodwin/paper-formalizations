import OnlineReachabilityPreservers.FullSevenPhaseDependentOrientation

/-! Choose a closing endpoint separately for each possible triangle
at each phase of its original closing row. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex

variable {I J V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype J] [Fintype V]

/-- Conditional cost when each closing pattern has its own side. -/
noncomputable def patternOrientedRowCharge (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L)
    (startSide : TriangleShiftPattern I V → Bool) : ℕ :=
  ∑ v : V, conditionalContactShiftCharge paths
    (patternOrientedPairShiftPatterns paths L initial startSide) (i,v) phase

noncomputable def patternOrientedRowMinimum (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L) : ℕ := by
  classical
  let costs := (univ : Finset (TriangleShiftPattern I V → Bool)).image
    (patternOrientedRowCharge paths initial i phase)
  exact costs.min' ⟨_,mem_image.mpr ⟨fun _ => false,mem_univ _,rfl⟩⟩

theorem exists_patternOrientedRowMinimum (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L) :
    ∃ startSide, patternOrientedRowCharge paths initial i phase startSide =
      patternOrientedRowMinimum paths initial i phase := by
  classical
  unfold patternOrientedRowMinimum
  exact (mem_image.mp (min'_mem _ _)).imp (fun _ h => h.2)

theorem patternOrientedRowMinimum_le (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L) (startSide : TriangleShiftPattern I V → Bool) :
    patternOrientedRowMinimum paths initial i phase ≤ patternOrientedRowCharge paths initial i phase startSide := by
  classical
  unfold patternOrientedRowMinimum
  exact min'_le _ _ (mem_image.mpr ⟨startSide,mem_univ _,rfl⟩)

noncomputable def patternPhaseContactCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ i, ∑ phase : Fin L, patternOrientedRowMinimum paths initial i phase

theorem patternPhaseContactCharge_le_phase_oriented (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    patternPhaseContactCharge paths L initial ≤ phaseOrientedContactCharge paths L initial := by
  classical
  unfold patternPhaseContactCharge phaseOrientedContactCharge
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro phase _
  apply le_min
  · exact patternOrientedRowMinimum_le paths initial i phase (fun _ => true)
  · exact patternOrientedRowMinimum_le paths initial i phase (fun _ => false)

theorem exists_shifted_pattern_contact_cover_with_weighted_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    {L : ℕ} (positive : 0 < L) (enough : 3 ≤ Fintype.card I) (initial : Finset (I × V))
    (cutWeight contactWeight : ℕ) :
    ∃ offset : I → Fin L, ∃ added : Finset (I × V),
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      (∀ tri : SplitCyclicTriangle paths pieces (·.fst), (tri.originalIncidences ∩ (initial ∪ added)).Nonempty) ∧
      L^3*(cutWeight*cuts.card+contactWeight*added.card) ≤
        L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0)) +
          contactWeight*patternPhaseContactCharge paths L initial := by
  classical
  choose chooseSide optimal using fun i (phase : Fin L) => exists_patternOrientedRowMinimum paths initial i phase
  let active (offset : I → Fin L) :=
    let cuts := shiftedRankCuts (fun i => (paths i).length) offset
    let pieces := packedPathPiece indexes cuts
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
    patternOrientedSplitRowPairs paths kept (·.fst) (fun t => chooseSide t.closing (offset t.closing) t)
  let cap (cell : I × V) (phase : Fin L) :=
    conditionalContactShiftCharge paths (patternOrientedPairShiftPatterns paths L initial (chooseSide cell.1 phase)) cell phase
  have paid : (∑ cell : I × V, ∑ phase, cap cell phase) = patternPhaseContactCharge paths L initial := by
    unfold patternPhaseContactCharge
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro phase _
    exact optimal i phase
  have bound (cell : I × V) (phase : Fin L) :=
    conditional_contact_active_phase_count_le paths enough cell phase
      (patternOrientedPairShiftPatterns paths L initial (chooseSide cell.1 phase)) active
      (fun pair t on => by
        obtain ⟨pattern, row, _⟩ := mem_filter.mp (mem_filter.mp on).1
        have distinct := (mem_filter.mp pattern).2
        exact ⟨row,distinct.1,distinct.2.1,distinct.2.2.1⟩)
      (fun offset fixed pair assigned inside => by
        have row := pairClosingContact_fst (mem_filter.mp assigned).2
        obtain ⟨t,on,closes,first,second⟩ := pattern_oriented_shifted_pair_active_event indexes ordered simple
          positive initial (fun t => chooseSide t.closing (offset t.closing) t) offset pair inside
        obtain ⟨listed, side⟩ := mem_filter.mp on
        have closing := (mem_filter.mp listed).2.1
        refine ⟨t, mem_filter.mpr ⟨listed, ?_⟩, closes, first,second⟩
        simpa only [closing, row, fixed] using side)
  obtain ⟨offset, score⟩ := exists_shifted_offsets_with_conditional_caps positive enough
    (fun i => (paths i).length) cutWeight contactWeight
    (fun offset => activeClosingContactCells paths (active offset)) Prod.fst cap bound
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered
    (shiftedRankCuts (fun i => (paths i).length) offset)
  exact ⟨offset, activeClosingContactCells paths (active offset),
    pattern_oriented_closing_cells_cover_split_triangles contiguous simple (@unique) initial
      (fun t => chooseSide t.closing (offset t.closing) t),
    score.trans_eq (congrArg (fun n => _ + contactWeight*n) paid)⟩

theorem regularization_list_frozen_full_seven_of_pattern_contact_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+patternPhaseContactCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_weighted_contact_phase_budget paths simple (@unique)
    free hn hp dense long initial (fun L => patternPhaseContactCharge paths L initial)
    (fun {_} positive three => exists_shifted_pattern_contact_cover_with_weighted_budget
      (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) simple (@unique)
      positive three initial (62*(∑ i, (paths i).length)) (117*p))
    span

theorem regularization_literal_frozen_full_seven_of_pattern_contact_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+patternPhaseContactCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_pattern_contact_budget paths simple (@unique)
        free hn hp dense long initial span

end OnlineReachabilityPreservers
