import OnlineReachabilityPreservers.FullSevenResidualTrianglePairs
import OnlineReachabilityPreservers.FullSevenExposedTriangleSpans

/-! Choose shifted original-position cuts by charging only triangle
row pairs that survive an initial original incidence mask. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

variable {I J V : Type*} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype J] [Fintype V]

/-- A split triangle surviving an original mask is a directed
triangle on the original rows after the same mask. -/
theorem splitCyclicTriangleRowPairs_subset_erased_original
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup) (initial : Finset (I × V)) :
    let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)
    splitCyclicTriangleRowPairs paths kept parent ⊆
      cyclicTriangleOriginalRowPairs (erasePieceIncidences paths initial) := by
  classical
  let dropped := liftOriginalIncidenceMask pieces parent initial
  let kept := erasePieceIncidences pieces dropped
  let surviving := erasePieceIncidences paths initial
  have alive {j x} (on : x ∈ kept j) : (parent j,x) ∉ initial := by
    intro removed
    obtain ⟨inPiece, safe⟩ := mem_erasePieceIncidences.mp on
    exact safe (mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, inPiece⟩, removed⟩)
  have project {j x y} (h : Before kept j x y) : Before surviving (parent j) x y :=
    (before_erase_iff_surviving_endpoints (simple (parent j))).mpr
      ⟨contiguous.project simple
        ((before_erase_iff_surviving_endpoints (contiguous.simple_of_simple_source simple j)).mp h).1,
        alive h.1, alive h.2.1⟩
  change splitCyclicTriangleRowPairs paths kept parent ⊆ cyclicTriangleOriginalRowPairs surviving
  intro pair inside
  obtain ⟨_, tri, row, other⟩ := mem_filter.mp inside
  have closing : Before surviving (parent tri.closingEndPiece) tri.x tri.y :=
    (before_erase_iff_surviving_endpoints (simple (parent tri.closingEndPiece))).mpr
      ⟨tri.closing, tri.sameClosingRow ▸ alive tri.xInStart, alive tri.yInEnd⟩
  have first := project tri.first
  have last := project tri.second
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [row]
  rcases other with h | h
  · rw [h]
    exact ⟨tri.firstDifferent, _, tri.secondDifferent.symm, tri.legsDifferent.symm,
      _, _, _, closing, Or.inl ⟨first,last⟩⟩
  · rw [h]
    exact ⟨tri.secondDifferent, _, tri.firstDifferent.symm, tri.legsDifferent,
      _, _, _, closing, Or.inr ⟨first,last⟩⟩

variable [LinearOrder I]

/-- The old-rank span sum, restricted to row pairs on triangles
that survive the initial original incidence mask. -/
noncomputable def survivingTriangleSpanCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ pair ∈ (cyclicTriangleOriginalRowPairs (erasePieceIncidences paths initial)).filter
    (fun pair => L < (paths pair.1).length),
    min L (cyclicTriangleRowUpper paths pair - cyclicTriangleRowLower paths pair)

omit [DecidableEq I] [Fintype J] [Fintype V] [LinearOrder I] in
/-- An initial mask that removes all directed triangles leaves zero
span charge. -/
theorem survivingTriangleSpanCharge_eq_zero_of_no_directed_triangle
    (paths : I → List V) (L : ℕ) (initial : Finset (I × V))
    (absent : IsEmpty (DirectedRowTriangle (erasePieceIncidences paths initial))) :
    survivingTriangleSpanCharge paths L initial = 0 := by
  classical
  have empty : cyclicTriangleOriginalRowPairs (erasePieceIncidences paths initial) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro pair inside
    obtain ⟨_, different, k, first, second, x, y, z, close, legs⟩ := mem_filter.mp inside
    rcases legs with ⟨u,v⟩ | ⟨u,v⟩
    · exact absent.false (DirectedRowTriangle.ofSteps different first.symm second.symm close u v)
    · exact absent.false (DirectedRowTriangle.ofSteps first.symm different second close u v)
  simp [survivingTriangleSpanCharge, empty]

omit [DecidableEq I] [Fintype J] [Fintype V] [LinearOrder I] in
private theorem splitCyclicTriangleRowPairs_subset_exposed
    {paths : I → List V} {pieces retained : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ j, (retained j).Sublist (pieces j)) :
    splitCyclicTriangleRowPairs paths retained parent ⊆ exposedCyclicTriangleRowPairs paths pieces parent := by
  classical
  have project {j x y} (h : Before retained j x y) : Before paths (parent j) x y :=
    contiguous.project simple
      (listBefore_of_sublist (contiguous.simple_of_simple_source simple j) (sub j) h)
  intro pair inside
  obtain ⟨_, tri, row, other⟩ := mem_filter.mp inside
  have first := project tri.first
  have last := project tri.second
  have make (step : CyclicTriangleClosingStep paths pair.1 pair.2 tri.x tri.y) :
      pair ∈ exposedCyclicTriangleRowPairs paths pieces parent :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, step.rowPair⟩,
      tri.x, tri.y, step, tri.closingStartPiece, tri.closingEndPiece,
        tri.separated, tri.sameClosingRow.trans row.symm, row.symm,
        (sub _).subset tri.xInStart, (sub _).subset tri.yInEnd⟩
  rcases other with h | h
  · apply make
    rw [row,h]
    exact ⟨tri.firstDifferent, tri.closing, _, _, tri.secondDifferent.symm, tri.legsDifferent.symm,
      Or.inl ⟨first,last⟩⟩
  · apply make
    rw [row,h]
    exact ⟨tri.secondDifferent, tri.closing, _, _, tri.firstDifferent.symm, tri.legsDifferent,
      Or.inr ⟨first,last⟩⟩

/-- Average original-rank offsets over only the triangles that survive
an initial original incidence mask. -/
theorem exists_shifted_cuts_with_residual_triangle_pair_bound
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L)
    (initial : Finset (I × V)) :
    ∃ offset : I → Fin L,
      let pieces := packedPathPiece indexes (shiftedRankCuts (fun i => (paths i).length) offset)
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      L*(splitCyclicTriangleRowPairs paths kept (·.fst)).card ≤ survivingTriangleSpanCharge paths L initial := by
  classical
  let candidates := (cyclicTriangleOriginalRowPairs (erasePieceIncidences paths initial)).filter
    (fun pair => L < (paths pair.1).length)
  obtain ⟨offset, bound⟩ := exists_row_offsets_with_crossing_bound positive candidates Prod.fst
    (cyclicTriangleRowLower paths) (cyclicTriangleRowUpper paths)
    (fun pair _ => cyclicTriangleRowLower_le_upper paths pair)
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let pieces := packedPathPiece indexes cuts
  let parent (i : PackedBlockIndex cuts) := i.fst
  let dropped := liftOriginalIncidenceMask pieces parent initial
  let kept := erasePieceIncidences pieces dropped
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered cuts
  have erased := splitCyclicTriangleRowPairs_subset_erased_original contiguous simple initial
  have exposed := splitCyclicTriangleRowPairs_subset_exposed contiguous simple (erasePieceIncidences_sublist pieces dropped)
  have crossed := exposed_cyclic_triangle_rows_subset_crossed indexes ordered positive offset
  refine ⟨offset, le_trans (Nat.mul_le_mul_left L (card_le_card ?_)) bound⟩
  intro pair inside
  obtain ⟨org, cut⟩ := mem_filter.mp (crossed (exposed inside))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨erased inside, (mem_filter.mp org).2⟩, cut⟩

/-- Choose shifted cuts after charging an original mask and the
old-rank spans of the surviving cyclic row pairs. -/
theorem regularization_list_frozen_full_seven_of_surviving_span_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 5*(L*initial.card+survivingTriangleSpanCharge paths L initial) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have enough : 8*p ≤ M := by
    have largest := Nat.le_max_right n p
    omega
  have positive : 0 < L := (four_average_width hp long).1
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  obtain ⟨offset, crossed⟩ := exists_shifted_cuts_with_residual_triangle_pair_bound indexes
    (fun _ _ => rfl) simple positive initial
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let pieces := packedPathPiece indexes cuts
  let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
  let Q := (splitCyclicTriangleRowPairs paths kept (·.fst)).card
  have budget : L*(5*(initial.card+Q)) ≤ L*M := by
    calc
      _ = 5*(L*initial.card+L*Q) := by ring
      _ ≤ 5*(L*initial.card+survivingTriangleSpanCharge paths L initial) :=
        Nat.mul_le_mul_left 5 (Nat.add_le_add_left crossed _)
      _ ≤ _ := span (Nat.lt_of_not_ge low)
  exact regularization_list_frozen_full_seven_of_residual_triangle_pairs paths simple (@unique) free
    hn hp dense long cuts (shiftedRankCuts_frozen_budget (fun i => (paths i).length) hp enough offset)
    (packedPathPiece_shifted_length simple indexes positive offset) initial
    (Nat.le_of_mul_le_mul_left budget positive)

/-- The same combined span budget gives a distinct nonempty witness. -/
theorem regularization_literal_frozen_full_seven_of_surviving_span_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 5*(L*initial.card+survivingTriangleSpanCharge paths L initial) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_surviving_span_charge paths simple (@unique) free
        hn hp dense long initial span

end OnlineReachabilityPreservers
