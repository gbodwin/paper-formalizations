import OnlineReachabilityPreservers.FullSevenRealizedContactPhases

/-! Choose a side of the closing comparison independently on each
original row before counting the resulting shifted contact cover. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

variable {I J V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype J] [Fintype V]

def SplitCyclicTriangle.shiftPattern {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (tri : SplitCyclicTriangle paths pieces parent) : TriangleShiftPattern I V :=
  ⟨parent tri.closingEndPiece, parent tri.firstPiece, parent tri.secondPiece, tri.x, tri.y, tri.z⟩

/-- Select a side for each individual closing pattern, retaining only
the ordered pair whose second row meets that side. -/
noncomputable def patternOrientedSplitRowPairs (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (startSide : TriangleShiftPattern I V → Bool) : Finset (I × I) := by
  classical
  exact univ.filter fun pair => ∃ tri : SplitCyclicTriangle paths pieces parent,
    pair.1 = parent tri.closingEndPiece ∧
      pair.2 = if startSide tri.shiftPattern then parent tri.secondPiece else parent tri.firstPiece

theorem pattern_oriented_closing_cells_cover_split_triangles
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) (initial : Finset (I × V))
    (startSide : TriangleShiftPattern I V → Bool) :
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)
    let active := patternOrientedSplitRowPairs paths kept parent startSide
    ∀ tri : SplitCyclicTriangle paths pieces parent,
      (tri.originalIncidences ∩ (initial ∪ activeClosingContactCells paths active)).Nonempty := by
  classical
  dsimp only
  intro tri
  by_cases prior : Disjoint tri.originalIncidences initial
  · let survivor := tri.retain_of_disjoint_mask contiguous simple initial prior
    obtain ⟨closing, first, second⟩ := survivor.comparisons_in_erased_original contiguous simple initial
    let row := parent tri.closingEndPiece
    by_cases earlier : startSide survivor.shiftPattern = true
    · have contact := pairClosingContact_eq_of_shared (@unique) survivor.secondDifferent
        (mem_erasePieceIncidences.mp closing.1).1 (mem_erasePieceIncidences.mp second.2.1).1
      refine ⟨(row, tri.x), mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp [row, SplitCyclicTriangle.originalIncidences, tri.sameClosingRow]
      · apply mem_union_right
        apply mem_filter.mpr
        refine ⟨mem_univ _, (row, parent tri.secondPiece), ?_, contact⟩
        exact mem_filter.mpr ⟨mem_univ _, survivor, rfl, by rw [ite_eq_left earlier]; rfl⟩
    · have contact := pairClosingContact_eq_of_shared (@unique) survivor.firstDifferent
        (mem_erasePieceIncidences.mp closing.2.1).1 (mem_erasePieceIncidences.mp first.1).1
      refine ⟨(row, tri.y), mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp [row, SplitCyclicTriangle.originalIncidences]
      · apply mem_union_right
        apply mem_filter.mpr
        refine ⟨mem_univ _, (row, parent tri.firstPiece), ?_, contact⟩
        exact mem_filter.mpr ⟨mem_univ _, survivor, rfl, by rw [ite_eq_right earlier]; rfl⟩
  · obtain ⟨cell, on⟩ := not_disjoint_iff_nonempty_inter.mp prior
    exact ⟨cell, mem_inter.mpr ⟨(mem_inter.mp on).1, mem_union_left _ (mem_inter.mp on).2⟩⟩

/-- A selected-side event must both survive and match the prescribed side. -/
noncomputable def patternOrientedPairShiftPatterns (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (startSide : TriangleShiftPattern I V → Bool) (pair : I × I) :
    Finset (TriangleShiftPattern I V) := by
  classical
  exact (survivingPairShiftPatterns paths L initial pair).filter fun t =>
    pair.2 = if startSide t then t.second else t.first

theorem pattern_oriented_shifted_pair_active_event {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (initial : Finset (I × V))
    (startSide : TriangleShiftPattern I V → Bool) (offset : I → Fin L) (pair : I × I)
    (inside : let cuts := shiftedRankCuts (fun i => (paths i).length) offset
              let pieces := packedPathPiece indexes cuts
              let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
              pair ∈ patternOrientedSplitRowPairs paths kept (·.fst) startSide) :
    ∃ t ∈ patternOrientedPairShiftPatterns paths L initial startSide pair,
      offset t.closing ∈ t.closingPhases paths L ∧ offset t.first ∈ t.firstPhases paths L ∧
        offset t.second ∈ t.secondPhases paths L := by
  classical
  obtain ⟨_, tri, row, side⟩ := mem_filter.mp inside
  let t := tri.shiftPattern
  obtain ⟨on, closes, first, last⟩ := mem_filter.mp
    (tri.to_active_shift_pattern indexes ordered simple positive offset initial)
  have carried : t.first = pair.2 ∨ t.second = pair.2 := by
    change pair.2 = (if startSide t then t.second else t.first) at side
    split_ifs at side
    · exact Or.inr side.symm
    · exact Or.inl side.symm
  exact ⟨t, mem_filter.mpr ⟨mem_filter.mpr ⟨on,row.symm,carried,⟨_,first⟩,⟨_,last⟩⟩,side⟩, closes, first, last⟩

/-- For each closing row, choose one endpoint of every split comparison
on that row, and charge only the other row meeting that endpoint. -/
noncomputable def orientedSplitCyclicTriangleRowPairs (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (startSide : I → Bool) : Finset (I × I) := by
  classical
  exact univ.filter fun pair =>
    ∃ tri : SplitCyclicTriangle paths pieces parent,
      pair.1 = parent tri.closingEndPiece ∧
        pair.2 = if startSide pair.1 then parent tri.secondPiece else parent tri.firstPiece

omit [LinearOrder I] [Fintype J] [Fintype V] in
theorem orientedSplitCyclicTriangleRowPairs_subset (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (startSide : I → Bool) :
    orientedSplitCyclicTriangleRowPairs paths pieces parent startSide ⊆ splitCyclicTriangleRowPairs paths pieces parent := by
  classical
  intro pair on
  obtain ⟨_, tri, row, side⟩ := mem_filter.mp on
  split_ifs at side with atStart
  · exact mem_filter.mpr ⟨mem_univ _, tri, row, Or.inr side⟩
  · exact mem_filter.mpr ⟨mem_univ _, tri, row, Or.inl side⟩

omit [LinearOrder I] [Fintype J] [Fintype V] in
private theorem orientedSplitCyclicTriangleRowPairs_eq_pattern (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (startSide : I → Bool) :
    orientedSplitCyclicTriangleRowPairs paths pieces parent startSide =
      patternOrientedSplitRowPairs paths pieces parent (fun t => startSide t.closing) := by
  classical
  ext pair
  simp only [orientedSplitCyclicTriangleRowPairs, patternOrientedSplitRowPairs, mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨tri,row,side⟩
  · have eq := congrArg (fun i : I => if startSide i then parent tri.secondPiece else parent tri.firstPiece) row
    exact ⟨tri,row,side.trans eq⟩
  · have eq := congrArg (fun i : I => if startSide i then parent tri.secondPiece else parent tri.firstPiece) row
    exact ⟨tri,row,side.trans eq.symm⟩

theorem oriented_closing_contact_cells_cover_split_triangles
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y) (initial : Finset (I × V)) (startSide : I → Bool) :
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)
    let active := orientedSplitCyclicTriangleRowPairs paths kept parent startSide
    ∀ tri : SplitCyclicTriangle paths pieces parent,
      (tri.originalIncidences ∩ (initial ∪ activeClosingContactCells paths active)).Nonempty := by
  dsimp only
  rw [orientedSplitCyclicTriangleRowPairs_eq_pattern]
  exact pattern_oriented_closing_cells_cover_split_triangles contiguous simple (@unique) initial
    (fun t => startSide t.closing)

/-- For a specified closing side, exclude triangles meeting the other
row of the pair at the other endpoint. -/
noncomputable def orientedPairShiftPatterns (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (startSide : I → Bool) (pair : I × I) : Finset (TriangleShiftPattern I V) := by
  classical
  exact (survivingPairShiftPatterns paths L initial pair).filter fun tri =>
    pair.2 = if startSide pair.1 then tri.second else tri.first

open scoped Sigma.Lex

private theorem orientedPairShiftPatterns_eq_pattern (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (startSide : I → Bool) (pair : I × I) :
    orientedPairShiftPatterns paths L initial startSide pair =
      patternOrientedPairShiftPatterns paths L initial (fun t => startSide t.closing) pair := by
  classical
  ext t
  simp only [orientedPairShiftPatterns, patternOrientedPairShiftPatterns, mem_filter]
  constructor <;> rintro ⟨on,side⟩ <;> refine ⟨on, ?_⟩
  · have row := (mem_filter.mp on).2.1
    exact side.trans (congrArg (fun i : I => if startSide i then t.second else t.first) row).symm
  · have row := (mem_filter.mp on).2.1
    exact side.trans (congrArg (fun i : I => if startSide i then t.second else t.first) row)

theorem oriented_shifted_residual_pair_active_event {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (initial : Finset (I × V))
    (startSide : I → Bool) (offset : I → Fin L) (pair : I × I)
    (inside : let cuts := shiftedRankCuts (fun i => (paths i).length) offset
              let pieces := packedPathPiece indexes cuts
              let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
              pair ∈ orientedSplitCyclicTriangleRowPairs paths kept (·.fst) startSide) :
    ∃ t ∈ orientedPairShiftPatterns paths L initial startSide pair,
      offset t.closing ∈ t.closingPhases paths L ∧ offset t.first ∈ t.firstPhases paths L ∧
        offset t.second ∈ t.secondPhases paths L := by
  dsimp only at inside
  rw [orientedSplitCyclicTriangleRowPairs_eq_pattern] at inside
  rw [orientedPairShiftPatterns_eq_pattern]
  exact pattern_oriented_shifted_pair_active_event indexes ordered simple positive initial
    (fun t => startSide t.closing) offset pair inside

/-- Pay for the contacts on a row when one side is used for that row. -/
noncomputable def orientedRowContactCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (i : I) (startSide : Bool) : ℕ :=
  ∑ v : V, contactPhaseCostFor paths
    (fun pair => pairShiftEventPhases paths L (orientedPairShiftPatterns paths L initial (fun _ => startSide) pair))
    (fun pair => pairShiftEventCharge paths L (orientedPairShiftPatterns paths L initial (fun _ => startSide) pair)) (i,v)

/-- Choose the cheaper side separately for each original closing row. -/
noncomputable def optimizedOrientedContactPhaseCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ i, min (orientedRowContactCharge paths L initial i true) (orientedRowContactCharge paths L initial i false)

private theorem contactPhaseChargeFor_oriented_eq_sum_rows (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (startSide : I → Bool) :
    contactPhaseChargeFor paths
      (fun pair => pairShiftEventPhases paths L (orientedPairShiftPatterns paths L initial startSide pair))
      (fun pair => pairShiftEventCharge paths L (orientedPairShiftPatterns paths L initial startSide pair)) =
      ∑ i, orientedRowContactCharge paths L initial i (startSide i) := by
  classical
  unfold contactPhaseChargeFor
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro v _
  apply contactPhaseCostFor_congr_row paths (i,v) <;>
    (intro pair row; change pair.1 = i at row; simp only [orientedPairShiftPatterns, row])

theorem exists_optimized_oriented_contact_sides (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    ∃ startSide : I → Bool, contactPhaseChargeFor paths
      (fun pair => pairShiftEventPhases paths L (orientedPairShiftPatterns paths L initial startSide pair))
      (fun pair => pairShiftEventCharge paths L (orientedPairShiftPatterns paths L initial startSide pair)) =
      optimizedOrientedContactPhaseCharge paths L initial := by
  classical
  let startSide (i : I) : Bool := decide
    (orientedRowContactCharge paths L initial i true ≤ orientedRowContactCharge paths L initial i false)
  refine ⟨startSide, ?_⟩
  rw [contactPhaseChargeFor_oriented_eq_sum_rows]
  unfold optimizedOrientedContactPhaseCharge
  apply sum_congr rfl
  intro i _
  by_cases better : orientedRowContactCharge paths L initial i true ≤ orientedRowContactCharge paths L initial i false
  · simp [startSide, better]
  · simp [startSide, better, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge better))]

theorem optimizedOrientedContactPhaseCharge_le_active (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    optimizedOrientedContactPhaseCharge paths L initial ≤ activeContactJointPhaseCharge paths L initial := by
  classical
  obtain ⟨startSide, charges⟩ := exists_optimized_oriented_contact_sides paths L initial
  rw [← charges]
  unfold contactPhaseChargeFor activeContactJointPhaseCharge
  apply sum_le_sum
  intro cell _
  have subset (pair : I × I) : orientedPairShiftPatterns paths L initial startSide pair ⊆
      survivingPairShiftPatterns paths L initial pair := filter_subset _ _
  exact contactPhaseCostFor_mono paths (fun pair => pairShiftEventPhases_mono paths L (subset pair))
    (fun pair => pairShiftEventCharge_mono paths L (subset pair)) cell

theorem exists_shifted_oriented_contact_cover_with_weighted_budget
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
          contactWeight*optimizedOrientedContactPhaseCharge paths L initial := by
  classical
  obtain ⟨startSide, charges⟩ := exists_optimized_oriented_contact_sides paths L initial
  let active (offset : I → Fin L) :=
    let cuts := shiftedRankCuts (fun i => (paths i).length) offset
    let pieces := packedPathPiece indexes cuts
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
    orientedSplitCyclicTriangleRowPairs paths kept (·.fst) startSide
  obtain ⟨offset, bound⟩ := exists_shifted_offsets_with_contact_patterns positive enough
    (orientedPairShiftPatterns paths L initial startSide) active cutWeight contactWeight
    (fun pair t on => by
      obtain ⟨pattern, row, _⟩ := mem_filter.mp (mem_filter.mp on).1
      have distinct := (mem_filter.mp pattern).2
      exact ⟨row,distinct.1,distinct.2.1,distinct.2.2.1⟩)
    (oriented_shifted_residual_pair_active_event indexes ordered simple positive initial startSide)
  let contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered
    (shiftedRankCuts (fun i => (paths i).length) offset)
  exact ⟨offset, activeClosingContactCells paths (active offset),
    oriented_closing_contact_cells_cover_split_triangles contiguous simple (@unique) initial startSide,
    bound.trans_eq (congrArg (fun n => _ + contactWeight*n) charges)⟩

theorem regularization_list_frozen_full_seven_of_oriented_contact_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+optimizedOrientedContactPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_weighted_contact_phase_budget paths simple (@unique)
    free hn hp dense long initial (fun L => optimizedOrientedContactPhaseCharge paths L initial)
    (fun {_} positive three => exists_shifted_oriented_contact_cover_with_weighted_budget
      (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) simple (@unique)
      positive three initial (62*(∑ i, (paths i).length)) (117*p))
    span

theorem regularization_literal_frozen_full_seven_of_oriented_contact_phase_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+optimizedOrientedContactPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_oriented_contact_phase_budget paths simple (@unique)
        free hn hp dense long initial span

end OnlineReachabilityPreservers
