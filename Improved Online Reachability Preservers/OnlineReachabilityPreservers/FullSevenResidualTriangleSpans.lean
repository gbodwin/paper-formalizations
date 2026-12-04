import OnlineReachabilityPreservers.FullSevenResidualTrianglePairs
import OnlineReachabilityPreservers.FullSevenExposedTriangleSpans

/-! Choose shifted original-position cuts by charging only triangle
row pairs that survive an initial original incidence mask. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

variable {I J V : Type*} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype J] [Fintype V]

omit [Fintype I] in
theorem SplitCyclicTriangle.comparisons_in_erased_original
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup) (initial : Finset (I × V))
    (tri : SplitCyclicTriangle paths
      (erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)) parent) :
    let surviving := erasePieceIncidences paths initial
    Before surviving (parent tri.closingEndPiece) tri.x tri.y ∧
      Before surviving (parent tri.firstPiece) tri.y tri.z ∧
      Before surviving (parent tri.secondPiece) tri.z tri.x := by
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
  have closing : Before surviving (parent tri.closingEndPiece) tri.x tri.y :=
    (before_erase_iff_surviving_endpoints (simple (parent tri.closingEndPiece))).mpr
      ⟨tri.closing, tri.sameClosingRow ▸ alive tri.xInStart, alive tri.yInEnd⟩
  exact ⟨closing, project tri.first, project tri.second⟩

omit [Fintype I] in
theorem SplitCyclicTriangle.closingSteps_in_erased_original
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup) (initial : Finset (I × V))
    (tri : SplitCyclicTriangle paths
      (erasePieceIncidences pieces (liftOriginalIncidenceMask pieces parent initial)) parent) :
    let surviving := erasePieceIncidences paths initial
    CyclicTriangleClosingStep surviving (parent tri.closingEndPiece) (parent tri.firstPiece) tri.x tri.y ∧
      CyclicTriangleClosingStep surviving (parent tri.closingEndPiece) (parent tri.secondPiece) tri.x tri.y := by
  obtain ⟨closing, first, last⟩ := tri.comparisons_in_erased_original contiguous simple initial
  exact ⟨⟨tri.firstDifferent, closing, _, _, tri.secondDifferent.symm, tri.legsDifferent.symm,
       Or.inl ⟨first,last⟩⟩,
    ⟨tri.secondDifferent, closing, _, _, tri.firstDifferent.symm, tri.legsDifferent,
      Or.inr ⟨first,last⟩⟩⟩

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
  dsimp only
  intro pair inside
  obtain ⟨_, tri, row, other⟩ := mem_filter.mp inside
  have steps := tri.closingSteps_in_erased_original contiguous simple initial
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases other with h | h
  · simpa only [row,h] using steps.1.rowPair
  · simpa only [row,h] using steps.2.rowPair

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

/-- Some independent shifts fit a weighted budget for cuts and
surviving split-triangle row pairs together. -/
theorem exists_shifted_residual_pairs_with_cut_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L)
    (cutWeight spanWeight : ℕ) (initial : Finset (I × V)) :
    ∃ offset : I → Fin L,
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      L*(cutWeight*cuts.card+spanWeight*(splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤
        cutWeight*(∑ i, (if L < (paths i).length then (paths i).length-1 else 0))+
          spanWeight*survivingTriangleSpanCharge paths L initial := by
  classical
  let candidates := (cyclicTriangleOriginalRowPairs (erasePieceIncidences paths initial)).filter
    (fun pair => L < (paths pair.1).length)
  obtain ⟨offset, bound⟩ := exists_shifted_row_offsets_with_weighted_cut_and_crossing_budget positive
    (fun i => (paths i).length) cutWeight spanWeight candidates Prod.fst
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
  refine ⟨offset, le_trans (Nat.mul_le_mul_left L
    (Nat.add_le_add_left (Nat.mul_le_mul_left spanWeight (card_le_card ?_)) _)) bound⟩
  intro pair inside
  obtain ⟨org, cut⟩ := mem_filter.mp (crossed (exposed inside))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨erased inside, (mem_filter.mp org).2⟩, cut⟩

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
  obtain ⟨offset, bound⟩ :=
    exists_shifted_residual_pairs_with_cut_budget indexes ordered simple positive 0 1 initial
  exact ⟨offset, by simpa using bound⟩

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

/-- Use the actual weighted budget of an original incidence mask that
hits every realized six-step repeat. -/
theorem regularization_list_frozen_full_seven_of_weighted_repeat_hits {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (enoughN : 8*n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (cuts : Finset (PackedBoundary paths))
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (hits : let pieces := packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts
      HitsSixStepRepeats paths pieces (·.fst) (liftOriginalIncidenceMask pieces (·.fst) initial))
    (pay : 62*(∑ i, (paths i).length)*cuts.card + 117*p*initial.card ≤ 55*p*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  let pieces := packedPathPiece indexes cuts
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes (fun _ _ => rfl) cuts
  let deleted := liftOriginalIncidenceMask pieces (·.fst) initial
  have safe := (fullSeven_erase_contiguous_pieces_iff_hits_six_step_repeats
    contiguous simple (@unique) free deleted).mpr hits
  let loss := (pieceIncidences pieces univ ∩ deleted).card
  let K := ∑ i, (erasePieceIncidences pieces deleted i).length
  have lossBound : loss ≤ initial.card :=
    (card_le_card inter_subset_right).trans (liftOriginalIncidenceMask_card_le contiguous initial)
  have count : K+loss=M :=
    (erasePieceIncidences_mass_add_loss (packedPathPiece_simple simple indexes cuts) univ deleted).trans
      (packedPathPiece_sum simple indexes cuts)
  have beforeCancel : 62*M*(p+cuts.card)+117*p*loss ≤ 117*p*K+117*p*loss := by
    calc
      _ = 62*M*p+(62*M*cuts.card+117*p*loss) := by ring
      _ ≤ 62*M*p+(62*M*cuts.card+117*p*initial.card) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ lossBound) _) _
      _ ≤ 62*M*p+55*p*M := Nat.add_le_add_left pay _
      _ = 117*p*(K+loss) := by rw [count]; ring
      _ = _ := by ring
  have massPaid := Nat.le_of_add_le_add_right beforeCancel
  have realPaid : (62:ℝ)/117*(M:ℝ)*(p+cuts.card:ℕ)≤p*(K:ℝ) := by
    have paid' : (62:ℝ)*(M:ℝ)*(p+cuts.card:ℕ) ≤ 117*(p:ℝ)*(K:ℝ) := by exact_mod_cast massPaid
    linarith only [paid']
  exact regularization_list_frozen_full_of_repaired_packed_pieces_of_mass_ratio
    (share := (62:ℝ)/117) paths simple hn hp enoughN long (by decide) indexes cuts
    width deleted safe realPaid (by norm_num)

theorem regularization_list_frozen_full_seven_of_weighted_extended_triangle_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (enoughN : 8*n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (cuts : Finset (PackedBoundary paths))
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (covers : ∀ tri : SplitCyclicTriangle paths
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts) (·.fst), tri.HasClosingExtensions →
      (tri.originalIncidences ∩ initial).Nonempty)
    (pay : 62*(∑ i, (paths i).length)*cuts.card + 117*p*initial.card ≤ 55*p*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes (fun _ _ => rfl) cuts
  exact regularization_list_frozen_full_seven_of_weighted_repeat_hits paths simple (@unique)
    free hn hp enoughN long initial cuts width
    (hitsSixStepRepeats_of_cover_extended_split_triangles contiguous simple (@unique) free initial covers) pay

theorem regularization_list_frozen_full_seven_of_weighted_original_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (enoughN : 8*n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (cuts : Finset (PackedBoundary paths))
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (covers : ∀ tri : SplitCyclicTriangle paths
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts) (·.fst),
      (tri.originalIncidences ∩ initial).Nonempty)
    (pay : 62*(∑ i, (paths i).length)*cuts.card + 117*p*initial.card ≤ 55*p*(∑ i, (paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_weighted_extended_triangle_cover paths simple (@unique)
    free hn hp enoughN long initial cuts width (fun tri _ => covers tri) pay

/-- The actual number of cuts and the remaining split-triangle
pairs can share one repair budget. -/
theorem regularization_list_frozen_full_seven_of_weighted_residual_pair_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (enoughN : 8*n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (cuts : Finset (PackedBoundary paths))
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (pay : let M := ∑ i, (paths i).length
      let pieces := packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      62*M*cuts.card + 117*p*(initial.card + (splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤ 55*p*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  let pieces := packedPathPiece indexes cuts
  let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
  let Q := (splitCyclicTriangleRowPairs paths kept (·.fst)).card
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes (fun _ _ => rfl) cuts
  obtain ⟨originalMask, _, covers, bound⟩ :=
    exists_split_cyclic_triangle_cover_of_residual_row_pairs contiguous simple (@unique) initial
  have paid : 62*M*cuts.card+117*p*originalMask.card ≤ 55*p*M :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left (117*p) bound) _).trans pay
  exact regularization_list_frozen_full_seven_of_weighted_original_cover paths simple (@unique) free
    hn hp enoughN long originalMask cuts width covers paid

private theorem weighted_cut_payment_of_averaged_spans
    {M p L cuts initial pairs charge boundaries : ℕ}
    (positive : 0 < L) (floor : 31*M ≤ 8*(L*p)) (cutAverage : boundaries ≤ M)
    (avg : L*(62*M*cuts+117*p*pairs) ≤ 62*M*boundaries+117*p*charge)
    (span : 3*(L*initial+charge) ≤ L*M) :
    62*M*cuts+117*p*(initial+pairs) ≤ 55*p*M := by
  have rawWeighted : L*(62*M*cuts+117*p*pairs) ≤ 62*M*M+117*p*charge :=
    avg.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cutAverage) _)
  have cutPay : 62*M*M ≤ 16*p*L*M := by
    have scaled := Nat.mul_le_mul_right (2*M) floor
    convert scaled using 1 <;> ring
  have spanPay : 117*p*(L*initial+charge) ≤ 39*p*L*M := by
    have scaled := Nat.mul_le_mul_left (39*p) span
    convert scaled using 1 <;> ring
  have budget : L*(62*M*cuts+117*p*(initial+pairs)) ≤ L*(55*p*M) := by
    calc
      _ = L*(62*M*cuts+117*p*pairs)+117*p*L*initial := by ring
      _ ≤ (62*M*M+117*p*charge)+117*p*L*initial := Nat.add_le_add_right rawWeighted _
      _ = 62*M*M+117*p*(L*initial+charge) := by ring
      _ ≤ 16*p*L*M+39*p*L*M := Nat.add_le_add cutPay spanPay
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left budget positive

/-- Jointly choosing shifted cuts and a residual repair can use a
one-third budget for the initial mask and the averaged surviving span cost. -/
theorem regularization_list_frozen_full_seven_of_surviving_span_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+survivingTriangleSpanCharge paths L initial) ≤ L*M) :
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
  have high := Nat.lt_of_not_ge low
  have enoughP : 8*p ≤ M := by
    have largest := Nat.le_max_right n p
    omega
  have enoughN : 8*n ≤ M := by
    have largest := Nat.le_max_left n p
    omega
  have positive : 0 < L := (four_average_width hp long).1
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  obtain ⟨offset, avg⟩ := exists_shifted_residual_pairs_with_cut_budget indexes
    (fun _ _ => rfl) simple positive (62*M) (117*p) initial
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  have cutAverage : (∑ i, (if L < (paths i).length then (paths i).length-1 else 0)) ≤ M := by
    exact sum_le_sum (fun i _ => by split <;> omega)
  have floor : 31*M ≤ 8*(L*p) := by
    have wide := four_average_width_product hp (M := M)
    change 31*M ≤ 8*((4*M/p)*p)
    omega
  have pay := weighted_cut_payment_of_averaged_spans positive floor cutAverage avg (span high)
  exact regularization_list_frozen_full_seven_of_weighted_residual_pair_budget paths simple (@unique)
    free hn hp enoughN long initial cuts (packedPathPiece_shifted_length simple indexes positive offset) pay

/-- The weighted one-third budget also retains a distinct nonempty
family at the starting averages. -/
theorem regularization_literal_frozen_full_seven_of_surviving_span_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+survivingTriangleSpanCharge paths L initial) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_surviving_span_third_budget paths simple (@unique) free
        hn hp dense long initial span

/-- Retain only closing comparisons of triangles surviving the mask, but
measure their endpoints in the original row used to place the cuts. -/
private noncomputable def filteredClosingRankPositions (paths : I → List V)
    (initial : Finset (I × V)) (closing : I → I → V → V → Prop) (pair : I × I) : Finset ℕ := by
  classical
  let kept := erasePieceIncidences paths initial
  exact ((kept pair.1).toFinset.filter fun v =>
    ∃ x y, closing pair.1 pair.2 x y ∧ (v = x ∨ v = y)).image
    (paths pair.1).idxOf

private noncomputable def filteredClosingRankLower (paths : I → List V)
    (initial : Finset (I × V)) (closing : I → I → V → V → Prop) (pair : I × I) : ℕ := by
  classical
  let ranks := filteredClosingRankPositions paths initial closing pair
  exact if nonempty : ranks.Nonempty then ranks.min' nonempty else 0

private noncomputable def filteredClosingRankUpper (paths : I → List V)
    (initial : Finset (I × V)) (closing : I → I → V → V → Prop) (pair : I × I) : ℕ := by
  classical
  let ranks := filteredClosingRankPositions paths initial closing pair
  exact if nonempty : ranks.Nonempty then ranks.max' nonempty else 0

omit [DecidableEq I] [Fintype I] [LinearOrder I] in
private theorem filteredClosingRankLower_le_upper (paths : I → List V)
    (initial : Finset (I × V)) (closing : I → I → V → V → Prop) (pair : I × I) :
    filteredClosingRankLower paths initial closing pair ≤ filteredClosingRankUpper paths initial closing pair := by
  classical
  unfold filteredClosingRankLower filteredClosingRankUpper
  dsimp only
  split_ifs with nonempty
  · exact le_max' _ _ (min'_mem _ _)
  · exact le_rfl

omit [DecidableEq I] [Fintype I] [LinearOrder I] in
private theorem filteredClosingStep_within_original_ranks {paths : I → List V}
    {initial : Finset (I × V)} {closing : I → I → V → V → Prop}
    {i j : I} {x y : V} (step : closing i j x y)
    (before : Before (erasePieceIncidences paths initial) i x y) :
    filteredClosingRankLower paths initial closing (i,j) ≤ (paths i).idxOf x ∧
      (paths i).idxOf y ≤ filteredClosingRankUpper paths initial closing (i,j) := by
  classical
  have left : (paths i).idxOf x ∈ filteredClosingRankPositions paths initial closing (i,j) :=
    mem_image.mpr ⟨x, mem_filter.mpr ⟨List.mem_toFinset.mpr before.1, x, y, step, Or.inl rfl⟩, rfl⟩
  have right : (paths i).idxOf y ∈ filteredClosingRankPositions paths initial closing (i,j) :=
    mem_image.mpr ⟨y, mem_filter.mpr ⟨List.mem_toFinset.mpr before.2.1, x, y, step, Or.inr rfl⟩, rfl⟩
  have nonempty : (filteredClosingRankPositions paths initial closing (i,j)).Nonempty := ⟨_, left⟩
  unfold filteredClosingRankLower filteredClosingRankUpper
  dsimp only
  rw [dite_eq_left nonempty, dite_eq_left nonempty]
  exact ⟨min'_le _ _ left, le_max' _ _ right⟩

private noncomputable def filteredClosingRankSpanCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) (closing : I → I → V → V → Prop) : ℕ :=
  ∑ pair ∈ (cyclicTriangleOriginalRowPairs (erasePieceIncidences paths initial)).filter
    (fun pair => L < (paths pair.1).length),
    min L (filteredClosingRankUpper paths initial closing pair - filteredClosingRankLower paths initial closing pair)

noncomputable def survivingClosingRankPositions (paths : I → List V)
    (initial : Finset (I × V)) (pair : I × I) : Finset ℕ :=
  filteredClosingRankPositions paths initial (CyclicTriangleClosingStep (erasePieceIncidences paths initial)) pair

noncomputable def survivingClosingRankLower (paths : I → List V)
    (initial : Finset (I × V)) (pair : I × I) : ℕ :=
  filteredClosingRankLower paths initial (CyclicTriangleClosingStep (erasePieceIncidences paths initial)) pair

noncomputable def survivingClosingRankUpper (paths : I → List V)
    (initial : Finset (I × V)) (pair : I × I) : ℕ :=
  filteredClosingRankUpper paths initial (CyclicTriangleClosingStep (erasePieceIncidences paths initial)) pair

/-- The surviving comparisons control the span, retaining the original ranks. -/
noncomputable def survivingClosingRankSpanCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  filteredClosingRankSpanCharge paths L initial (CyclicTriangleClosingStep (erasePieceIncidences paths initial))

omit [DecidableEq I] [Fintype I] [LinearOrder I] in
theorem survivingClosingRankLower_le_upper (paths : I → List V)
    (initial : Finset (I × V)) (pair : I × I) :
    survivingClosingRankLower paths initial pair ≤ survivingClosingRankUpper paths initial pair :=
  filteredClosingRankLower_le_upper paths initial (CyclicTriangleClosingStep (erasePieceIncidences paths initial)) pair

omit [DecidableEq I] [Fintype I] [LinearOrder I] in
theorem survivingClosingStep_within_original_ranks {paths : I → List V}
    {initial : Finset (I × V)} {i j : I} {x y : V}
    (step : CyclicTriangleClosingStep (erasePieceIncidences paths initial) i j x y) :
    survivingClosingRankLower paths initial (i,j) ≤ (paths i).idxOf x ∧
      (paths i).idxOf y ≤ survivingClosingRankUpper paths initial (i,j) :=
  filteredClosingStep_within_original_ranks step step.2.1

omit [DecidableEq I] [Fintype I] [LinearOrder I] in
theorem survivingClosingRankPositions_subset (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (initial : Finset (I × V)) (pair : I × I) :
    survivingClosingRankPositions paths initial pair ⊆ cyclicTriangleRowPositions paths pair.1 pair.2 := by
  classical
  intro rank inside
  unfold survivingClosingRankPositions filteredClosingRankPositions at inside
  unfold cyclicTriangleRowPositions
  simp only [mem_image, mem_filter] at inside ⊢
  obtain ⟨v, ⟨on, x, y, step, endpoint⟩, eq⟩ := inside
  obtain ⟨ne, close, k, z, first, second, legs⟩ := step
  have lift {i a b} (h : Before (erasePieceIncidences paths initial) i a b) : Before paths i a b :=
    listBefore_of_sublist (simple i) (erasePieceIncidences_sublist paths initial i) h
  refine ⟨v, ⟨List.mem_toFinset.mpr
      ((erasePieceIncidences_sublist paths initial _).subset (List.mem_toFinset.mp on)),
    x, y, ⟨ne, lift close, k, z, first, second, ?_⟩, endpoint⟩, eq⟩
  rcases legs with ⟨u,v⟩ | ⟨u,v⟩
  · exact Or.inl ⟨lift u,lift v⟩
  · exact Or.inr ⟨lift u,lift v⟩

omit [DecidableEq I] [LinearOrder I] in
theorem survivingClosingRankSpanCharge_le (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (L : ℕ) (initial : Finset (I × V)) :
    survivingClosingRankSpanCharge paths L initial ≤ survivingTriangleSpanCharge paths L initial := by
  classical
  unfold survivingClosingRankSpanCharge filteredClosingRankSpanCharge survivingTriangleSpanCharge
  apply sum_le_sum
  intro pair _
  apply min_le_min_left
  have subset := survivingClosingRankPositions_subset paths simple initial pair
  by_cases nonempty : (filteredClosingRankPositions paths initial
      (CyclicTriangleClosingStep (erasePieceIncidences paths initial)) pair).Nonempty
  · have originalNonempty := nonempty.mono subset
    unfold filteredClosingRankLower filteredClosingRankUpper cyclicTriangleRowLower cyclicTriangleRowUpper
    dsimp only
    rw [dite_eq_left nonempty, dite_eq_left nonempty, dite_eq_left originalNonempty, dite_eq_left originalNonempty]
    have upper := le_max' _ _ (subset (max'_mem _ nonempty))
    have lower := min'_le _ _ (subset (min'_mem _ nonempty))
    omega
  · simp [filteredClosingRankLower, filteredClosingRankUpper, nonempty]

private theorem exists_shifted_residual_pairs_with_filtered_rank_cut_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    {L : ℕ} (positive : 0 < L)
    (cutWeight spanWeight : ℕ) (initial : Finset (I × V))
    (closing : I → I → V → V → Prop)
    (survives : ∀ {i j x y}, closing i j x y →
      CyclicTriangleClosingStep (erasePieceIncidences paths initial) i j x y)
    (project : ∀ (offset : I → Fin L),
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      ∀ tri : SplitCyclicTriangle paths kept (·.fst),
      closing tri.closingEndPiece.fst tri.firstPiece.fst tri.x tri.y ∧
        closing tri.closingEndPiece.fst tri.secondPiece.fst tri.x tri.y) :
    ∃ offset : I → Fin L,
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      L*(cutWeight*cuts.card+spanWeight*(splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤
        cutWeight*(∑ i, (if L < (paths i).length then (paths i).length-1 else 0))+
          spanWeight*filteredClosingRankSpanCharge paths L initial closing := by
  classical
  let candidates := (cyclicTriangleOriginalRowPairs (erasePieceIncidences paths initial)).filter
    (fun pair => L < (paths pair.1).length)
  obtain ⟨offset, bound⟩ := exists_shifted_row_offsets_with_weighted_cut_and_crossing_budget positive
    (fun i => (paths i).length) cutWeight spanWeight candidates Prod.fst
    (filteredClosingRankLower paths initial closing) (filteredClosingRankUpper paths initial closing)
    (fun pair _ => filteredClosingRankLower_le_upper paths initial closing pair)
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let pieces := packedPathPiece indexes cuts
  let parent (i : PackedBlockIndex cuts) := i.fst
  let dropped := liftOriginalIncidenceMask pieces parent initial
  let kept := erasePieceIncidences pieces dropped
  have leCount : (splitCyclicTriangleRowPairs paths kept parent).card ≤
      (candidates.filter (fun pair =>
        (filteredClosingRankLower paths initial closing pair+(offset pair.1).val)/L ≠
          (filteredClosingRankUpper paths initial closing pair+(offset pair.1).val)/L)).card := by
    apply card_le_card
    intro pair inside
    obtain ⟨_, tri, row, other⟩ := mem_filter.mp inside
    have steps := project offset tri
    have step : closing pair.1 pair.2 tri.x tri.y := by
      rcases other with h | h
      · simpa only [row,h] using steps.1
      · simpa only [row,h] using steps.2
    have xOn : tri.x ∈ pieces tri.closingStartPiece := (erasePieceIncidences_sublist pieces dropped _).subset tri.xInStart
    have yOn : tri.y ∈ pieces tri.closingEndPiece := (erasePieceIncidences_sublist pieces dropped _).subset tri.yInEnd
    have start : tri.closingStartPiece.fst = pair.1 := tri.sameClosingRow.trans row.symm
    have forward : Before paths tri.closingStartPiece.fst tri.x tri.y := by
      rw [start, row]
      exact tri.closing
    obtain ⟨long, split⟩ := divided_rank_ne_of_distinct_shifted_pieces indexes ordered positive offset
      tri.separated tri.sameClosingRow xOn yOn forward
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (survives step).rowPair⟩,
      by simpa only [start] using long⟩, ?_⟩
    have splitOnPair : ((paths pair.1).idxOf tri.x+(offset pair.1).val)/L ≠
        ((paths pair.1).idxOf tri.y+(offset pair.1).val)/L := by
      simpa only [start] using split
    obtain ⟨low, high⟩ := filteredClosingStep_within_original_ranks step (survives step).2.1
    have first := Nat.div_le_div_right (c := L) (Nat.add_le_add_right low (offset pair.1).val)
    have middle := Nat.div_le_div_right (c := L)
      (Nat.add_le_add_right (show (paths pair.1).idxOf tri.x ≤ (paths pair.1).idxOf tri.y by
        rw [← start]; exact forward.2.2.le) (offset pair.1).val)
    have last := Nat.div_le_div_right (c := L) (Nat.add_le_add_right high (offset pair.1).val)
    intro equal
    exact splitOnPair (Nat.le_antisymm middle (last.trans (equal.ge.trans first)))
  exact ⟨offset, le_trans (Nat.mul_le_mul_left L
    (Nat.add_le_add_left (Nat.mul_le_mul_left spanWeight leCount) _)) bound⟩

theorem exists_shifted_residual_pairs_with_endpoint_cut_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L)
    (cutWeight spanWeight : ℕ) (initial : Finset (I × V)) :
    ∃ offset : I → Fin L,
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      L*(cutWeight*cuts.card+spanWeight*(splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤
        cutWeight*(∑ i, (if L < (paths i).length then (paths i).length-1 else 0))+
          spanWeight*survivingClosingRankSpanCharge paths L initial :=
  exists_shifted_residual_pairs_with_filtered_rank_cut_budget indexes ordered positive cutWeight spanWeight initial
    (CyclicTriangleClosingStep (erasePieceIncidences paths initial)) (fun h => h)
    fun _offset tri => tri.closingSteps_in_erased_original
      (packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered _) simple initial

private theorem regularization_list_frozen_full_seven_of_filtered_span_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (closing : ℕ → Fin p → Fin p → Fin n → Fin n → Prop)
    (survives : ∀ {L i j x y}, closing L i j x y →
      CyclicTriangleClosingStep (erasePieceIncidences paths initial) i j x y)
    (project : ∀ {L : ℕ}, 0 < L → ∀ (offset : Fin p → Fin L),
      let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      ∀ tri : SplitCyclicTriangle paths kept (·.fst),
        closing L tri.closingEndPiece.fst tri.firstPiece.fst tri.x tri.y ∧
          closing L tri.closingEndPiece.fst tri.secondPiece.fst tri.x tri.y)
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+filteredClosingRankSpanCharge paths L initial (closing L)) ≤ L*M) :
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
  have high := Nat.lt_of_not_ge low
  have enoughP : 8*p ≤ M := by
    have largest := Nat.le_max_right n p
    omega
  have enoughN : 8*n ≤ M := by
    have largest := Nat.le_max_left n p
    omega
  have positive : 0 < L := (four_average_width hp long).1
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  obtain ⟨offset, avg⟩ := exists_shifted_residual_pairs_with_filtered_rank_cut_budget indexes
    (fun _ _ => rfl) positive (62*M) (117*p) initial (closing L)
    (fun h => survives h) (project positive)
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  have cutAverage : (∑ i, (if L < (paths i).length then (paths i).length-1 else 0)) ≤ M := by
    exact sum_le_sum (fun i _ => by split <;> omega)
  have floor : 31*M ≤ 8*(L*p) := by
    have wide := four_average_width_product hp (M := M)
    change 31*M ≤ 8*((4*M/p)*p)
    omega
  have pay := weighted_cut_payment_of_averaged_spans positive floor cutAverage avg (span high)
  exact regularization_list_frozen_full_seven_of_weighted_residual_pair_budget paths simple (@unique)
    free hn hp enoughN long initial cuts (packedPathPiece_shifted_length simple indexes positive offset) pay

/-- Use only the closing ranks of surviving triangles to choose cuts
and obtain a frozen witness of mass at least one 104th of the input. -/
theorem regularization_list_frozen_full_seven_of_surviving_endpoint_span_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+survivingClosingRankSpanCharge paths L initial) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_filtered_span_third_budget paths simple (@unique)
    free hn hp dense long initial (fun _ => CyclicTriangleClosingStep (erasePieceIncidences paths initial))
    (fun h => h)
    (fun {_} _ _offset tri => tri.closingSteps_in_erased_original
      (packedPathPiece_disjointContiguousPieces_of_original_ranks
        (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) _)
      simple initial) span

/-- The surviving endpoint span guarantee also keeps paths distinct
and nonempty. -/
theorem regularization_literal_frozen_full_seven_of_surviving_endpoint_span_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+survivingClosingRankSpanCharge paths L initial) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_surviving_endpoint_span_third_budget paths simple (@unique) free
        hn hp dense long initial span

omit [DecidableEq I] [Fintype V] in
/-- Endpoints in one shifted piece were fewer than one width apart
in the original row, even after incidences are erased from the piece. -/
theorem original_rank_gap_lt_of_mem_shifted_piece {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    {j : PackedBlockIndex (shiftedRankCuts (fun i => (paths i).length) offset)} {x y : V}
    (xOn : x ∈ packedPathPiece indexes _ j) (yOn : y ∈ packedPathPiece indexes _ j)
    (forward : Before paths j.fst x y) :
    (paths j.fst).idxOf y - (paths j.fst).idxOf x < L := by
  let i := j.fst
  let len (i : I) := (paths i).length
  let cuts := shiftedRankCuts len offset
  obtain ⟨xOn, xTag⟩ := (mem_packedPathPiece indexes cuts j x).mp xOn
  obtain ⟨yOn, yTag⟩ := (mem_packedPathPiece indexes cuts j y).mp yOn
  by_cases long : L < len i
  · rw [packedPathBlock_mem indexes cuts xOn] at xTag
    rw [packedPathBlock_mem indexes cuts yOn] at yTag
    let xPos := indexes.rank i ⟨x, xOn⟩
    let yPos := indexes.rank i ⟨y, yOn⟩
    have xBound : xPos ≤ yPos := by
      change xPos.val ≤ yPos.val
      simpa only [xPos, yPos, ordered] using forward.2.2.le
    have same := (rankBlock_shifted_eq_iff_equal_div len positive offset long xBound).mp (xTag.trans yTag.symm)
    have quotient : ((paths i).idxOf x+(offset i).val)/L = ((paths i).idxOf y+(offset i).val)/L := by
      simpa only [xPos, yPos, ordered] using same
    have xEq := Nat.div_add_mod ((paths i).idxOf x+(offset i).val) L
    have yEq := Nat.div_add_mod ((paths i).idxOf y+(offset i).val) L
    have yRem := Nat.mod_lt ((paths i).idxOf y+(offset i).val) positive
    rw [quotient] at xEq
    change (paths i).idxOf y - (paths i).idxOf x < L
    omega
  · have yBound := List.idxOf_lt_length_of_mem yOn
    change (paths i).idxOf y < (paths i).length at yBound
    change (paths i).idxOf y - (paths i).idxOf x < L
    dsimp only [len] at long
    omega

/-- A surviving closing comparison whose other two original gaps fit
within a width-`L` piece. -/
def WidthFeasibleClosingStep (paths : I → List V) (initial : Finset (I × V))
    (L : ℕ) (i j : I) (x y : V) : Prop :=
  let rows := erasePieceIncidences paths initial
  i ≠ j ∧ Before rows i x y ∧ ∃ (k : I) (z : V), k ≠ i ∧ k ≠ j ∧
    ((Before rows j y z ∧ (paths j).idxOf z - (paths j).idxOf y < L ∧
      Before rows k z x ∧ (paths k).idxOf x - (paths k).idxOf z < L) ∨
     (Before rows k y z ∧ (paths k).idxOf z - (paths k).idxOf y < L ∧
      Before rows j z x ∧ (paths j).idxOf x - (paths j).idxOf z < L))

omit [DecidableEq I] [LinearOrder I] [Fintype I] [Fintype V] in
theorem WidthFeasibleClosingStep.toClosingStep {paths : I → List V}
    {initial : Finset (I × V)} {L : ℕ} {i j : I} {x y : V}
    (step : WidthFeasibleClosingStep paths initial L i j x y) :
    CyclicTriangleClosingStep (erasePieceIncidences paths initial) i j x y := by
  obtain ⟨ne, close, k, z, distinct, other, legs⟩ := step
  refine ⟨ne, close, k, z, distinct, other, ?_⟩
  rcases legs with ⟨u,_,v,_⟩ | ⟨u,_,v,_⟩
  · exact Or.inl ⟨u,v⟩
  · exact Or.inr ⟨u,v⟩

theorem SplitCyclicTriangle.closingSteps_with_feasible_legs
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    (initial : Finset (I × V))
    (tri : let cuts := shiftedRankCuts (fun i => (paths i).length) offset
           let pieces := packedPathPiece indexes cuts
           SplitCyclicTriangle paths
             (erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)) (·.fst)) :
    WidthFeasibleClosingStep paths initial L tri.closingEndPiece.fst tri.firstPiece.fst tri.x tri.y ∧
      WidthFeasibleClosingStep paths initial L tri.closingEndPiece.fst tri.secondPiece.fst tri.x tri.y := by
  classical
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let pieces := packedPathPiece indexes cuts
  let parent (i : PackedBlockIndex cuts) := i.fst
  let dropped := liftOriginalIncidenceMask pieces parent initial
  let kept := erasePieceIncidences pieces dropped
  let surviving := erasePieceIncidences paths initial
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered cuts
  obtain ⟨closing, first, last⟩ := tri.comparisons_in_erased_original contiguous simple initial
  have gap {j x y} (h : Before kept j x y) (step : Before surviving (parent j) x y) :
      (paths (parent j)).idxOf y - (paths (parent j)).idxOf x < L := by
    have original := listBefore_of_sublist (simple (parent j))
      (erasePieceIncidences_sublist paths initial (parent j)) step
    have sub := erasePieceIncidences_sublist pieces dropped j
    exact original_rank_gap_lt_of_mem_shifted_piece indexes ordered positive offset
      (sub.subset h.1) (sub.subset h.2.1) original
  have firstGap := gap tri.first first
  have lastGap := gap tri.second last
  exact ⟨⟨tri.firstDifferent, closing, _, _, tri.secondDifferent.symm, tri.legsDifferent.symm,
       Or.inl ⟨first, firstGap, last, lastGap⟩⟩,
    ⟨tri.secondDifferent, closing, _, _, tri.firstDifferent.symm, tri.legsDifferent,
      Or.inr ⟨first, firstGap, last, lastGap⟩⟩⟩

/-- Charge only closing comparisons whose other two original rank gaps fit in a piece. -/
noncomputable def widthFeasibleClosingRankSpanCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  filteredClosingRankSpanCharge paths L initial (WidthFeasibleClosingStep paths initial L)

omit [DecidableEq I] [LinearOrder I] in
/-- Removing closing comparisons with infeasible legs can only decrease the span charge. -/
theorem widthFeasibleClosingRankSpanCharge_le (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) :
    widthFeasibleClosingRankSpanCharge paths L initial ≤ survivingClosingRankSpanCharge paths L initial := by
  classical
  unfold widthFeasibleClosingRankSpanCharge survivingClosingRankSpanCharge filteredClosingRankSpanCharge
  apply sum_le_sum
  intro pair _
  apply min_le_min_left
  let tight := WidthFeasibleClosingStep paths initial L
  let wide := CyclicTriangleClosingStep (erasePieceIncidences paths initial)
  have subset : filteredClosingRankPositions paths initial tight pair ⊆
      filteredClosingRankPositions paths initial wide pair := by
    intro rank inside
    unfold filteredClosingRankPositions at inside ⊢
    simp only [mem_image, mem_filter] at inside ⊢
    obtain ⟨v, ⟨on, x, y, step, endpoint⟩, eq⟩ := inside
    exact ⟨v, ⟨on, x, y, step.toClosingStep, endpoint⟩, eq⟩
  change filteredClosingRankUpper paths initial tight pair - filteredClosingRankLower paths initial tight pair ≤
    filteredClosingRankUpper paths initial wide pair - filteredClosingRankLower paths initial wide pair
  by_cases nonempty : (filteredClosingRankPositions paths initial tight pair).Nonempty
  · have widerNonempty := nonempty.mono subset
    unfold filteredClosingRankLower filteredClosingRankUpper
    dsimp only
    rw [dite_eq_left nonempty, dite_eq_left nonempty, dite_eq_left widerNonempty, dite_eq_left widerNonempty]
    have upper := le_max' _ _ (subset (max'_mem _ nonempty))
    have lower := min'_le _ _ (subset (min'_mem _ nonempty))
    omega
  · simp [filteredClosingRankLower, filteredClosingRankUpper, nonempty]

theorem exists_shifted_residual_pairs_with_width_feasible_cut_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L)
    (cutWeight spanWeight : ℕ) (initial : Finset (I × V)) :
    ∃ offset : I → Fin L,
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      L*(cutWeight*cuts.card+spanWeight*(splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤
        cutWeight*(∑ i, (if L < (paths i).length then (paths i).length-1 else 0))+
          spanWeight*widthFeasibleClosingRankSpanCharge paths L initial :=
  exists_shifted_residual_pairs_with_filtered_rank_cut_budget indexes ordered positive cutWeight spanWeight initial
    (WidthFeasibleClosingStep paths initial L) (fun h => h.toClosingStep)
    fun offset tri => tri.closingSteps_with_feasible_legs indexes ordered simple positive offset initial

/-- Exclude triangles with an overlong leg when choosing shifted cuts
and obtain a frozen witness of mass at least one 104th of the input. -/
theorem regularization_list_frozen_full_seven_of_width_feasible_span_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+widthFeasibleClosingRankSpanCharge paths L initial) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_filtered_span_third_budget paths simple (@unique)
    free hn hp dense long initial (WidthFeasibleClosingStep paths initial)
    (fun h => h.toClosingStep)
    (fun {_} positive offset tri => tri.closingSteps_with_feasible_legs
      (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) simple positive offset initial)
    span

/-- The width-feasible span guarantee also keeps paths distinct
and nonempty. -/
theorem regularization_literal_frozen_full_seven_of_width_feasible_span_third_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L*initial.card+widthFeasibleClosingRankSpanCharge paths L initial) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_width_feasible_span_third_budget paths simple (@unique) free
        hn hp dense long initial span

omit [DecidableEq I] [LinearOrder I] in
/-- Count any collection of shifts with realizable closing comparisons
by the width-feasible original-rank intervals. -/
theorem width_feasible_closing_phase_card_sum_le {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L)
    (initial : Finset (I × V)) (phases : I × I → Finset (Fin L))
    (witness : ∀ pair offset, offset ∈ phases pair → L < (paths pair.1).length ∧
      ∃ x y, WidthFeasibleClosingStep paths initial L pair.1 pair.2 x y ∧
        ((paths pair.1).idxOf x+offset.val)/L ≠ ((paths pair.1).idxOf y+offset.val)/L) :
    (∑ pair, (phases pair).card) ≤ widthFeasibleClosingRankSpanCharge paths L initial := by
  classical
  let candidates := (cyclicTriangleOriginalRowPairs (erasePieceIncidences paths initial)).filter
    (fun pair => L < (paths pair.1).length)
  let closing := WidthFeasibleClosingStep paths initial L
  change (∑ pair, (phases pair).card) ≤
    ∑ pair ∈ candidates, min L
      (filteredClosingRankUpper paths initial closing pair - filteredClosingRankLower paths initial closing pair)
  have filtered : (univ : Finset (I × I)).filter (fun pair => pair ∈ candidates) = candidates := by
    ext pair
    simp
  rw [← filtered, sum_filter]
  apply sum_le_sum
  intro pair _
  split_ifs with on
  · refine (card_le_card ?_).trans (shifted_div_cross_card positive
      (filteredClosingRankLower_le_upper paths initial closing pair))
    intro offset inside
    obtain ⟨_, x, y, step, crosses⟩ := witness pair offset inside
    obtain ⟨low, high⟩ := filteredClosingStep_within_original_ranks step step.toClosingStep.2.1
    have forward := listBefore_of_sublist (simple pair.1) (erasePieceIncidences_sublist paths initial pair.1)
      step.toClosingStep.2.1
    have first := Nat.div_le_div_right (c := L) (Nat.add_le_add_right low offset.val)
    have middle := Nat.div_le_div_right (c := L) (Nat.add_le_add_right forward.2.2.le offset.val)
    have last := Nat.div_le_div_right (c := L) (Nat.add_le_add_right high offset.val)
    exact mem_filter.mpr ⟨mem_univ _, fun equal =>
      crosses (Nat.le_antisymm middle (last.trans (equal.ge.trans first)))⟩
  · apply (card_eq_zero.mpr ?_).le
    apply eq_empty_iff_forall_notMem.mpr
    intro offset inside
    obtain ⟨long, _, _, step, _⟩ := witness pair offset inside
    exact on (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, step.toClosingStep.rowPair⟩,long⟩)

end OnlineReachabilityPreservers
