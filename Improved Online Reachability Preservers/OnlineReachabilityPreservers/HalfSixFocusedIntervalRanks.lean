import Mathlib.Data.List.NodupEquivFin
import OnlineReachabilityPreservers.HalfSixResidualIntervalMatching

/-! Ranks may be measured in selected subsequences without deleting
the other cells from the input to the regularization proof. -/

namespace OnlineReachabilityPreservers
open Finset
open scoped Sym2

private def focusCell {n p : ℕ} {paths focus : Fin p → List (Fin n)}
    (sub : ∀ i, (focus i).Sublist (paths i)) : OccupiedPathCell focus ↪ OccupiedPathCell paths where
  toFun a := ⟨a.val, mem_pieceIncidences.mpr ⟨mem_univ _, (sub a.val.1).subset
    (mem_pieceIncidences.mp a.property).2⟩⟩
  inj' _ _ same := Subtype.ext (congrArg (fun a : OccupiedPathCell paths => a.val) same)

/-- Lift the pairs measured in the selected rows into the original occupied cells. -/
noncomputable def focusedNearbyOccupiedPairs {n p : ℕ}
    (paths focus : Fin p → List (Fin n)) (sub : ∀ i, (focus i).Sublist (paths i))
    (R C : ℕ) : Finset (Sym2 (OccupiedPathCell paths)) :=
  (nearbyOccupiedPairs focus R C).image (Sym2.map (focusCell sub))

theorem focusedNearbyOccupiedPairs_card_le {n p : ℕ}
    (paths focus : Fin p → List (Fin n)) (sub : ∀ i, (focus i).Sublist (paths i))
    (R C : ℕ) : (focusedNearbyOccupiedPairs paths focus sub R C).card ≤
      (R + C) * (pieceIncidences focus univ).card :=
  card_image_le.trans (nearbyOccupiedPairs_card_le focus R C)

/-- Measure the row and vertex occurrence ranks in selected cell
subsequences. The interval patterns are still those of the full input. -/
def HalfSixIntervalFocusedNearbyPairs {n p : ℕ}
    (paths focus : Fin p → List (Fin n)) (R C : ℕ) : Prop :=
  ∀ cells ∈ halfSixIntervalRepairPatterns paths,
    ∃ a b : OccupiedPathCell focus, a.val ∈ cells ∧ b.val ∈ cells ∧ NearbyOccupiedCells R C a b

/-- Focused ranks give a cell-pair cover sized by the chosen cells. -/
theorem exists_halfSixIntervalCellPairCover_of_focused_nearby {n p R C : ℕ}
    (paths focus : Fin p → List (Fin n))
    (sub : ∀ i, (focus i).Sublist (paths i))
    (locality : HalfSixIntervalFocusedNearbyPairs paths focus R C) :
    ∃ pairs : Finset (Sym2 (OccupiedPathCell paths)), HalfSixIntervalCellPairCover paths pairs ∧
      pairs.card ≤ (R + C) * (pieceIncidences focus univ).card := by
  classical
  let lift := focusCell sub
  refine ⟨focusedNearbyOccupiedPairs paths focus sub R C, ?_,
    focusedNearbyOccupiedPairs_card_le paths focus sub R C⟩
  intro cells on
  obtain ⟨a,b,inA,inB,close⟩ := locality cells on
  exact ⟨lift a,lift b,inA,inB,fun eq => close.ne (lift.injective eq),
    mem_image_of_mem (Sym2.map lift) close.mem_nearbyOccupiedPairs⟩

/-- Extend the pairs found in a selected rank order by a matching bound
on the obstructions they leave uncovered. -/
theorem exists_halfSixIntervalCellPairCover_of_focused_and_uncovered_matching {n p R C P : ℕ}
    (paths focus : Fin p → List (Fin n)) (sub : ∀ i, (focus i).Sublist (paths i))
    (bounded : ∀ chosen, BipartitePairMatching
      (halfSixUncoveredIntervalRepairPairs paths (focusedNearbyOccupiedPairs paths focus sub R C)) chosen →
      chosen.card ≤ P) :
    ∃ pairs : Finset (Sym2 (OccupiedPathCell paths)), HalfSixIntervalCellPairCover paths pairs ∧
      pairs.card ≤ (R + C) * (pieceIncidences focus univ).card + P := by
  obtain ⟨pairs,cover,_,count⟩ := exists_halfSixIntervalCellPairCover_of_uncovered_matching
    paths (focusedNearbyOccupiedPairs paths focus sub R C) bounded
  exact ⟨pairs,cover,count.trans (Nat.add_le_add_right (focusedNearbyOccupiedPairs_card_le paths focus sub R C) _)⟩

/-- The union of the occupied cells used by actual interval obstructions. -/
noncomputable def halfSixIntervalCornerCells {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Fin p × Fin n) :=
  (halfSixIntervalRepairPatterns paths).biUnion id

theorem halfSixIntervalCornerCells_supported {n p : ℕ} (paths : Fin p → List (Fin n)) :
    halfSixIntervalCornerCells paths ⊆ pieceIncidences paths univ := by
  classical
  intro cell on
  obtain ⟨pattern,obstruction,here⟩ := mem_biUnion.mp on
  exact halfSixIntervalRepairPatterns_supported obstruction here

/-- The row order restricted to the occupied corners of interval obstructions. -/
noncomputable def halfSixIntervalCornerRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (i : Fin p) : List (Fin n) := by
  classical
  exact (paths i).filter fun v => decide ((i,v) ∈ halfSixIntervalCornerCells paths)

theorem halfSixIntervalCornerRows_sublist {n p : ℕ}
    (paths : Fin p → List (Fin n)) (i : Fin p) :
    (halfSixIntervalCornerRows paths i).Sublist (paths i) :=
  List.filter_sublist

theorem mem_halfSixIntervalCornerRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (i : Fin p) (v : Fin n) :
    v ∈ halfSixIntervalCornerRows paths i ↔ (i,v) ∈ halfSixIntervalCornerCells paths := by
  classical
  simp only [halfSixIntervalCornerRows, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun on => ⟨(mem_pieceIncidences.mp
    (halfSixIntervalCornerCells_supported paths on)).2, on⟩⟩

theorem pieceIncidences_halfSixIntervalCornerRows {n p : ℕ} (paths : Fin p → List (Fin n)) :
    pieceIncidences (halfSixIntervalCornerRows paths) univ = halfSixIntervalCornerCells paths := by
  ext ⟨i,v⟩
  simp only [mem_pieceIncidences, mem_univ, true_and, mem_halfSixIntervalCornerRows]

private theorem close_idxOf_of_sublist {A : Type*} [DecidableEq A]
    {small large : List A} (sub : small.Sublist large) (simple : large.Nodup)
    {a b : A} (inA : a ∈ small) (inB : b ∈ small) {D : ℕ}
    (earlier : large.idxOf a < large.idxOf b) (close : large.idxOf b ≤ large.idxOf a + D) :
    small.idxOf a < small.idxOf b ∧ small.idxOf b ≤ small.idxOf a + D := by
  obtain ⟨embed, embeds⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp sub
  have rank (v : A) (on : v ∈ small) : embed (small.idxOf v) = large.idxOf v := by
    have someV := (embeds (small.idxOf v)).symm.trans (List.getElem?_idxOf on)
    obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp someV
    exact (simple.idxOf_getElem _ bound).symm.trans (congrArg large.idxOf value)
  have order : small.idxOf a < small.idxOf b := by
    apply embed.lt_iff_lt.mp
    rwa [rank a inA, rank b inB]
  have gap := embed.strictMono.add_le_nat (small.idxOf b - small.idxOf a) (small.idxOf a)
  rw [Nat.sub_add_cancel order.le, rank a inA, rank b inB] at gap
  exact ⟨order,by omega⟩

private def focusedOccurrences {n p : ℕ} (paths : Fin p → List (Fin n)) (v : Fin n) :
    Finset (Fin p) :=
  occurrences (fun i => (paths i).toFinset) v

private theorem close_in_smaller_focus {n p R C : ℕ} {small large : Fin p → List (Fin n)}
    (sub : ∀ i, (small i).Sublist (large i)) (simple : ∀ i, (large i).Nodup)
    {a b : OccupiedPathCell small}
    (close : NearbyOccupiedCells R C (focusCell sub a) (focusCell sub b)) :
    NearbyOccupiedCells R C a b := by
  have inA : a.val.2 ∈ small a.val.1 := (mem_pieceIncidences.mp a.property).2
  have inB : b.val.2 ∈ small b.val.1 := (mem_pieceIncidences.mp b.property).2
  rcases close with ⟨same,earlier,distance⟩ | ⟨same,earlier,distance⟩
  · change a.val.1 = b.val.1 at same
    change (large a.val.1).idxOf a.val.2 < (large b.val.1).idxOf b.val.2 at earlier
    change (large b.val.1).idxOf b.val.2 ≤ (large a.val.1).idxOf a.val.2 + R at distance
    rw [← same] at earlier distance inB
    obtain ⟨order,gap⟩ := close_idxOf_of_sublist (sub a.val.1) (simple a.val.1) inA inB earlier distance
    left
    change a.val.1 = b.val.1 ∧ (small a.val.1).idxOf a.val.2 < (small b.val.1).idxOf b.val.2 ∧
      (small b.val.1).idxOf b.val.2 ≤ (small a.val.1).idxOf a.val.2 + R
    rw [← same]
    exact ⟨rfl,order,gap⟩
  · change a.val.2 = b.val.2 at same
    let S := focusedOccurrences small a.val.2
    let L := focusedOccurrences large a.val.2
    have order : S.sort.Sublist L.sort := by
      apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
      · apply (sort_nodup S _).subperm
        intro i on
        have onS : i ∈ S := by simpa using on
        have present := List.mem_toFinset.mp
          ((mem_occurrences (marks := fun j => (small j).toFinset)).mp onS)
        have onL : i ∈ L := mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset present))
        simpa using onL
      · exact pairwise_sort _ _
      · exact pairwise_sort _ _
    have rowA : a.val.1 ∈ S := mem_occurrences.mpr (List.mem_toFinset.mpr inA)
    have rowB : b.val.1 ∈ S := mem_occurrences.mpr (List.mem_toFinset.mpr (same.symm ▸ inB))
    have sortA : a.val.1 ∈ S.sort := by simpa using rowA
    have sortB : b.val.1 ∈ S.sort := by simpa using rowB
    change (focusedOccurrences large a.val.2).sort.idxOf a.val.1 <
      (focusedOccurrences large b.val.2).sort.idxOf b.val.1 at earlier
    change (focusedOccurrences large b.val.2).sort.idxOf b.val.1 ≤
      (focusedOccurrences large a.val.2).sort.idxOf a.val.1 + C at distance
    rw [← same] at earlier distance
    obtain ⟨early,gap⟩ := close_idxOf_of_sublist order (sort_nodup L _) sortA sortB earlier distance
    right
    change a.val.2 = b.val.2 ∧
      (focusedOccurrences small a.val.2).sort.idxOf a.val.1 <
        (focusedOccurrences small b.val.2).sort.idxOf b.val.1 ∧
      (focusedOccurrences small b.val.2).sort.idxOf b.val.1 ≤
        (focusedOccurrences small a.val.2).sort.idxOf a.val.1 + C
    rw [← same]
    exact ⟨rfl,early,gap⟩

/-- The canonical corner rows are contained in every ordered selection
that keeps all interval corners. -/
theorem halfSixIntervalCornerRows_sublist_of_retaining_corners {n p : ℕ}
    (paths focus : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (focus i).Sublist (paths i))
    (retains : halfSixIntervalCornerCells paths ⊆ pieceIncidences focus univ) (i : Fin p) :
    (halfSixIntervalCornerRows paths i).Sublist (focus i) := by
  classical
  let keep (v : Fin n) := decide ((i,v) ∈ halfSixIntervalCornerCells paths)
  let focused := (focus i).filter keep
  have subset : focused.Sublist (halfSixIntervalCornerRows paths i) := (sub i).filter keep
  have same : focused.toFinset = (halfSixIntervalCornerRows paths i).toFinset := by
    ext v
    simp only [List.mem_toFinset, mem_halfSixIntervalCornerRows, focused, List.mem_filter, keep, decide_eq_true_eq]
    exact ⟨And.right, fun on => ⟨(mem_pieceIncidences.mp (retains on)).2,on⟩⟩
  have simpleCore := (halfSixIntervalCornerRows_sublist paths i).nodup (simple i)
  have length : focused.length = (halfSixIntervalCornerRows paths i).length := by
    rw [← List.toFinset_card_of_nodup (subset.nodup simpleCore), same, List.toFinset_card_of_nodup simpleCore]
  rw [← subset.eq_of_length length]
  exact List.filter_sublist

/-- Among ordered selections retaining every interval corner, testing
only the canonical corner rows suffices. -/
theorem halfSixIntervalFocusedNearbyPairs_on_corner_rows {n p R C : ℕ}
    (paths focus : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (focus i).Sublist (paths i))
    (retains : halfSixIntervalCornerCells paths ⊆ pieceIncidences focus univ)
    (locality : HalfSixIntervalFocusedNearbyPairs paths focus R C) :
    HalfSixIntervalFocusedNearbyPairs paths (halfSixIntervalCornerRows paths) R C := by
  classical
  let rows := halfSixIntervalCornerRows paths
  have coreSub := halfSixIntervalCornerRows_sublist_of_retaining_corners paths focus simple sub retains
  intro cells on
  obtain ⟨a,b,inA,inB,close⟩ := locality cells on
  have occupied (x : Fin p × Fin n) (mem : x ∈ cells) : x ∈ pieceIncidences rows univ := by
    rw [show rows = halfSixIntervalCornerRows paths from rfl, pieceIncidences_halfSixIntervalCornerRows]
    exact mem_biUnion.mpr ⟨cells,on,mem⟩
  let x : OccupiedPathCell rows := ⟨a.val,occupied a.val inA⟩
  let y : OccupiedPathCell rows := ⟨b.val,occupied b.val inB⟩
  exact ⟨x,y,inA,inB,close_in_smaller_focus coreSub (fun i => (sub i).nodup (simple i))
    (a := x) (b := y) close⟩

theorem halfSixIntervalFocusedNearbyPairs_corner_rows_iff {n p R C : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) :
    HalfSixIntervalFocusedNearbyPairs paths (halfSixIntervalCornerRows paths) R C ↔
      ∃ focus : Fin p → List (Fin n), (∀ i, (focus i).Sublist (paths i)) ∧
        halfSixIntervalCornerCells paths ⊆ pieceIncidences focus univ ∧
        HalfSixIntervalFocusedNearbyPairs paths focus R C := by
  constructor
  · intro locality
    exact ⟨_,halfSixIntervalCornerRows_sublist paths,
      (pieceIncidences_halfSixIntervalCornerRows paths).symm.subset,locality⟩
  · rintro ⟨focus,sub,retains,locality⟩
    exact halfSixIntervalFocusedNearbyPairs_on_corner_rows paths focus simple sub retains locality

local notation "Before" => SourceAudit.BeforeIn

/-- Focused row and occurrence ranks give the indexed witness when
their pair count fits the linear budget on the original input. -/
theorem regularization_list_output_average_half_six_of_focused_nearby
    {n p R C K : ℕ} (paths focus : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (focus i).Sublist (paths i))
    (locality : HalfSixIntervalFocusedNearbyPairs paths focus R C)
    (count : (R + C) * (pieceIncidences focus univ).card ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * K + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨pairs, cover, bounded⟩ := exists_halfSixIntervalCellPairCover_of_focused_nearby paths focus sub locality
  exact regularization_list_output_average_half_six_of_linear_cell_pairs
    paths simple pairs cover (bounded.trans count) free hn hp dense long

/-- Focused row and occurrence ranks give the distinct nonempty witness when
their pair count fits the linear budget on the original input. -/
theorem regularization_literal_output_average_half_six_of_focused_nearby
    {n p R C K : ℕ} (paths focus : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (sub : ∀ i, (focus i).Sublist (paths i))
    (locality : HalfSixIntervalFocusedNearbyPairs paths focus R C)
    (count : (R + C) * (pieceIncidences focus univ).card ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * K + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨pairs, cover, bounded⟩ := exists_halfSixIntervalCellPairCover_of_focused_nearby paths focus sub locality
  exact regularization_literal_output_average_half_six_of_linear_cell_pairs
    paths distinct valid pairs cover (bounded.trans count) free hn hp dense

/-- The combined focused and matching bound gives the indexed witness. -/
theorem regularization_list_output_average_half_six_of_focused_and_uncovered_matching
    {n p R C P K : ℕ} (paths focus : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (focus i).Sublist (paths i))
    (bounded : ∀ chosen, BipartitePairMatching
      (halfSixUncoveredIntervalRepairPairs paths (focusedNearbyOccupiedPairs paths focus sub R C)) chosen →
      chosen.card ≤ P)
    (count : (R + C) * (pieceIncidences focus univ).card + P ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * K + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨pairs, cover, bounded⟩ := exists_halfSixIntervalCellPairCover_of_focused_and_uncovered_matching paths focus sub bounded
  exact regularization_list_output_average_half_six_of_linear_cell_pairs
    paths simple pairs cover (bounded.trans count) free hn hp dense long

/-- The combined focused and matching bound gives the distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_focused_and_uncovered_matching
    {n p R C P K : ℕ} (paths focus : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (sub : ∀ i, (focus i).Sublist (paths i))
    (bounded : ∀ chosen, BipartitePairMatching
      (halfSixUncoveredIntervalRepairPairs paths (focusedNearbyOccupiedPairs paths focus sub R C)) chosen →
      chosen.card ≤ P)
    (count : (R + C) * (pieceIncidences focus univ).card + P ≤ K * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * K + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨pairs, cover, bounded⟩ := exists_halfSixIntervalCellPairCover_of_focused_and_uncovered_matching paths focus sub bounded
  exact regularization_literal_output_average_half_six_of_linear_cell_pairs
    paths distinct valid pairs cover (bounded.trans count) free hn hp dense

/-- Ordered sublists preserve the whole support census exactly when
they contain every original interval corner. -/
theorem halfSixIntervalRepairPairs_sublist_eq_iff_retains_corners {n p : ℕ}
    (paths cut : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (cut i).Sublist (paths i)) :
    halfSixIntervalRepairPairs cut = halfSixIntervalRepairPairs paths ↔
      halfSixIntervalCornerCells paths ⊆ pieceIncidences cut univ := by
  classical
  constructor
  · intro same cell here
    obtain ⟨cells,on,here⟩ := mem_biUnion.mp here
    rw [halfSixIntervalRepairPatterns_eq_pair_unions] at on
    obtain ⟨pair,original,rfl⟩ := mem_image.mp on
    have kept : pair ∈ halfSixIntervalRepairPairs cut := same.symm ▸ original
    exact ((mem_halfSixIntervalRepairPairs_sublist_iff simple sub).mp kept).2 here
  · intro keeps
    ext pair
    rw [mem_halfSixIntervalRepairPairs_sublist_iff simple sub]
    refine ⟨And.left,fun on => ⟨on, fun cell here => keeps ?_⟩⟩
    exact mem_biUnion.mpr ⟨pair.1 ∪ pair.2, by
      rw [halfSixIntervalRepairPatterns_eq_pair_unions]
      exact mem_image_of_mem _ on, here⟩

/-- Restricting every row to its original interval corners preserves
the exact bridge-cycle support pairs. -/
theorem halfSixIntervalRepairPairs_corner_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) :
    halfSixIntervalRepairPairs (halfSixIntervalCornerRows paths) = halfSixIntervalRepairPairs paths := by
  apply (halfSixIntervalRepairPairs_sublist_eq_iff_retains_corners paths _ simple
    (halfSixIntervalCornerRows_sublist paths)).mpr
  rw [pieceIncidences_halfSixIntervalCornerRows]

/-- The corner rows also preserve the distinct occupied sets of
interval obstructions. -/
theorem halfSixIntervalRepairPatterns_corner_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) :
    halfSixIntervalRepairPatterns (halfSixIntervalCornerRows paths) = halfSixIntervalRepairPatterns paths := by
  rw [halfSixIntervalRepairPatterns_eq_pair_unions, halfSixIntervalRepairPatterns_eq_pair_unions,
    halfSixIntervalRepairPairs_corner_rows paths simple]

end OnlineReachabilityPreservers
