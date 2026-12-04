import OnlineReachabilityPreservers.FullSevenRepeatPacking

/-! Charge disjoint cutoff-seven obstructions to the original row pairs
that occur on cyclic comparison triangles. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {I J V : Type*} [DecidableEq J] [DecidableEq V] [Fintype J] [Fintype V]

/-- Two distinct original rows support comparisons on the same
cyclic triangle of three distinct rows. -/
def CyclicTriangleRowPair (paths : I → List V) (i j : I) : Prop :=
  i ≠ j ∧ ∃ k : I, k ≠ i ∧ k ≠ j ∧ ∃ x y z : V, Before paths i x y ∧
    ((Before paths j y z ∧ Before paths k z x) ∨ (Before paths k y z ∧ Before paths j z x))

/-- A contact charges the shared label in one used piece to an
ordered pair of distinct original rows. -/
structure SixStepRepeatContact (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (cells : Finset (J × V)) where
  piece : J
  other : I
  label : V
  inSet : (piece, label) ∈ cells
  inPiece : label ∈ pieces piece
  inParent : label ∈ paths (parent piece)
  inOther : label ∈ paths other
  cycle : CyclicTriangleRowPair paths (parent piece) other

/-- The two intervening comparisons of a realized repeat charge two
different ordered pairs of original rows. -/
theorem sixStepRepeatIncidenceSets_two_contacts {paths : I → List V} {pieces : J → List V}
    {parent : J → I} (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) {cells : Finset (J × V)}
    (eligible : cells ∈ sixStepRepeatIncidenceSets paths pieces parent) :
    ∃ first last : SixStepRepeatContact paths pieces parent cells,
      parent first.piece = parent last.piece ∧ first.other ≠ last.other ∧ first.piece ≠ last.piece := by
  classical
  obtain ⟨river, arc, x, y, w, a, same, riverStep, kept, rfl⟩ := (mem_filter.mp eligible).2
  have riverOld := contiguous.project simple riverStep
  have freeSix : BridgeFree (Before paths) 6 := fun d small => free (by omega)
  have noShort := noShortOtherRowWalk_of_fullFree_unique_le_six paths (@unique) freeSix le_rfl
  have shortest {q} (walk : OtherRowWalk paths (parent river) x y q) : 6 ≤ q := by
    by_contra! shorter
    exact (noShort (by omega) riverOld).false walk
  have beforeReturn : w.row a.val ≠ w.row (a.val+1) := by
    intro equal
    have gap := shortest_otherRowWalk_repeat_gap w (fun walk => shortest walk) (@unique)
      (show a.val < a.val+1 by omega) (show a.val+1 < 6 by omega) equal
    omega
  have afterReturn : w.row (a.val+2) ≠ w.row (a.val+3) := by
    intro equal
    have gap := shortest_otherRowWalk_repeat_gap w (fun walk => shortest walk) (@unique)
      (show a.val+2 < a.val+3 by omega) (show a.val+3 < 6 by omega) equal
    omega
  have differentReturns : w.row (a.val+1) ≠ w.row (a.val+2) := by
    intro equal
    have gap := shortest_otherRowWalk_repeat_gap w (fun walk => shortest walk) (@unique)
      (show a.val+1 < a.val+2 by omega) (show a.val+2 < 6 by omega) equal
    omega
  have mainBack : Before paths (w.row a.val) (w.vertex (a.val+3)) (w.vertex (a.val+1)) := by
    have later := (w.step (a.val+3) (by omega)).2
    rw [← same] at later
    have earlier := (w.step a.val (by omega)).2
    have back := (shortest_otherRowWalk w (fun walk => shortest walk)).2
      a.val (a.val+3) (by omega) (by omega) same
    rw [← same] at back
    exact ⟨later.1, earlier.2.1, later.2.2.trans (back.2.2.trans earlier.2.2)⟩
  have returnLeft := (w.step (a.val+1) (by omega)).2
  have returnRight := (w.step (a.val+2) (by omega)).2
  have earlyEnd : a.val+1+1 = a.val+2 := by omega
  have lateEnd : a.val+2+1 = a.val+3 := by omega
  rw [earlyEnd] at returnLeft
  rw [lateEnd] at returnRight
  have firstCycle : CyclicTriangleRowPair paths (w.row a.val) (w.row (a.val+1)) :=
    ⟨beforeReturn, w.row (a.val+2), (same.symm ▸ afterReturn), differentReturns.symm,
      _, _, _, mainBack, Or.inl ⟨returnLeft, returnRight⟩⟩
  have lastCycle : CyclicTriangleRowPair paths (w.row (a.val+3)) (w.row (a.val+2)) :=
    ⟨afterReturn.symm, w.row (a.val+1), same ▸ beforeReturn.symm, differentReturns,
      _, _, _, same ▸ mainBack, Or.inr ⟨returnLeft, returnRight⟩⟩
  let i : Fin 6 := ⟨a.val, by omega⟩
  let j : Fin 6 := ⟨a.val+3, by omega⟩
  let first : SixStepRepeatContact paths pieces parent (sixStepRepeatIncidences arc w.vertex a) := {
    piece := arc i
    other := w.row (a.val+1)
    label := w.vertex (a.val+1)
    inSet := by
      unfold sixStepRepeatIncidences
      apply mem_insert_of_mem
      exact mem_insert_self _ _
    inPiece := (kept i).2.2.1
    inParent := (contiguous.project simple (kept i).2).2.1
    inOther := (w.step (a.val+1) (by omega)).2.1
    cycle := (kept i).1 ▸ firstCycle
  }
  let last : SixStepRepeatContact paths pieces parent (sixStepRepeatIncidences arc w.vertex a) := {
    piece := arc j
    other := w.row (a.val+2)
    label := w.vertex (a.val+3)
    inSet := by
      unfold sixStepRepeatIncidences
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      exact mem_insert_self _ _
    inPiece := (kept j).2.1
    inParent := (contiguous.project simple (kept j).2).1
    inOther := (w.step (a.val+2) (by omega)).2.2.1
    cycle := (kept j).1 ▸ lastCycle
  }
  refine ⟨first, last, ?_, differentReturns, ?_⟩
  · change parent (arc i) = parent (arc j)
    exact (kept i).1.trans (same.trans (kept j).1.symm)
  · intro equal
    have positions := congrArg Fin.val (arc.injective equal)
    change a.val = a.val+3 at positions
    omega

/-- Count each ordered pair of rows on a cyclic comparison triangle
once, regardless of how many triangles use it. -/
noncomputable def cyclicTriangleOriginalRowPairs [Fintype I] (paths : I → List V) : Finset (I × I) := by
  classical
  exact univ.filter fun pair => CyclicTriangleRowPair paths pair.1 pair.2

omit [Fintype J] [Fintype V] in
private theorem twice_disjoint_contact_packing_le_triangle_pairs [Fintype I]
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (packing : Finset (Finset (J × V)))
    (disjoint : (packing : Set (Finset (J × V))).PairwiseDisjoint id)
    (choices : ∀ s : packing, ∃ first last : SixStepRepeatContact paths pieces parent s.val,
      first.other ≠ last.other) :
    2*packing.card ≤ (cyclicTriangleOriginalRowPairs paths).card := by
  classical
  choose first last otherDistinct using choices
  let contact (s : packing) (color : Bool) : SixStepRepeatContact paths pieces parent s.val :=
    if color then first s else last s
  let charge (input : packing × Bool) : cyclicTriangleOriginalRowPairs paths :=
    let c := contact input.1 input.2
    ⟨(parent c.piece, c.other), mem_filter.mpr ⟨mem_univ _, c.cycle⟩⟩
  have injective : Function.Injective charge := by
    rintro ⟨a, ca⟩ ⟨b, cb⟩ equal
    let left := contact a ca
    let right := contact b cb
    have both : (parent left.piece, left.other) = (parent right.piece, right.other) :=
      congrArg Subtype.val equal
    have parentEq : parent left.piece = parent right.piece := congrArg Prod.fst both
    have otherEq : left.other = right.other := congrArg Prod.snd both
    have labelEq : left.label = right.label := unique left.cycle.1 left.inParent left.inOther
      (parentEq.symm ▸ right.inParent) (otherEq.symm ▸ right.inOther)
    have pieceEq : left.piece = right.piece := by
      by_contra separate
      exact contiguous.2 separate parentEq left.inPiece (labelEq.symm ▸ right.inPiece)
    have footprintEq : a = b := by
      apply Subtype.ext
      by_contra separate
      have sameCell : (left.piece, left.label) = (right.piece, right.label) := Prod.ext pieceEq labelEq
      exact Finset.disjoint_left.mp (disjoint a.property b.property separate) left.inSet (sameCell.symm ▸ right.inSet)
    subst b
    refine Prod.ext rfl ?_
    cases ca <;> cases cb
    · rfl
    · exact ((otherDistinct a).symm otherEq).elim
    · exact (otherDistinct a otherEq).elim
    · rfl
  have bound := Fintype.card_le_of_injective charge injective
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.mul_comm] using bound

/-- A disjoint packing uses two ordered row pairs on cyclic triangles
per member. No ordered pair is shared by two packed members. -/
theorem twice_repeat_packing_card_le_cyclic_triangle_row_pairs [Fintype I]
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (packing : Finset (Finset (J × V))) (eligible : packing ⊆ sixStepRepeatIncidenceSets paths pieces parent)
    (disjoint : (packing : Set (Finset (J × V))).PairwiseDisjoint id) :
    2*packing.card ≤ (cyclicTriangleOriginalRowPairs paths).card := by
  apply twice_disjoint_contact_packing_le_triangle_pairs contiguous (@unique) packing disjoint
  intro s
  obtain ⟨first, last, _, different, _⟩ :=
    sixStepRepeatIncidenceSets_two_contacts contiguous simple (@unique) free (eligible s.property)
  exact ⟨first, last, different⟩

/-- A two-cell set chooses certified contacts in the two distinct
pieces of one realized repeated row. -/
noncomputable def sixStepContactPairs (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Finset (Finset (J × V)) := by
  classical
  exact univ.filter fun pair => ∃ footprint ∈ sixStepRepeatIncidenceSets paths pieces parent,
    ∃ first last : SixStepRepeatContact paths pieces parent footprint,
      parent first.piece = parent last.piece ∧ first.other ≠ last.other ∧ first.piece ≠ last.piece ∧
      pair = {(first.piece, first.label), (last.piece, last.label)}

private def SixStepRepeatContact.restrict {paths : I → List V} {pieces : J → List V} {parent : J → I}
    {old new : Finset (J × V)} (c : SixStepRepeatContact paths pieces parent old)
    (included : (c.piece, c.label) ∈ new) : SixStepRepeatContact paths pieces parent new :=
  { c with inSet := included }

/-- Hitting the two-cell sets costs at most one deletion per
distinct ordered row pair on a cyclic comparison triangle. -/
theorem exists_six_step_hit_mask_of_cyclic_triangle_row_pairs [Fintype I]
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (contiguous : DisjointContiguousPieces paths pieces parent)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7) :
    ∃ deleted ⊆ pieceIncidences pieces univ, HitsSixStepRepeats paths pieces parent deleted ∧
      deleted.card ≤ (cyclicTriangleOriginalRowPairs paths).card := by
  classical
  let family := sixStepContactPairs paths pieces parent
  have size (s : Finset (J × V)) (on : s ∈ family) : s.card = 2 := by
    obtain ⟨_, _, first, last, _, _, distinct, rfl⟩ := (mem_filter.mp on).2
    exact card_pair (fun eq => distinct (congrArg Prod.fst eq))
  obtain ⟨packing, eligible, disjoint, _, hits, charge⟩ :=
    exists_maximum_disjoint_pattern_packing family 2
      (fun s on => card_pos.mp (by rw [size s on]; decide)) (fun s on => (size s on).le)
  let deleted := packing.biUnion id
  have bound : 2*packing.card ≤ (cyclicTriangleOriginalRowPairs paths).card := by
    apply twice_disjoint_contact_packing_le_triangle_pairs contiguous (@unique) packing disjoint
    intro s
    obtain ⟨_, _, first, last, _, different, _, eq⟩ := (mem_filter.mp (eligible s.property)).2
    have firstOn : (first.piece, first.label) ∈ s.val := by rw [eq]; simp
    have lastOn : (last.piece, last.label) ∈ s.val := by rw [eq]; simp
    exact ⟨first.restrict firstOn, last.restrict lastOn, different⟩
  have occupied : deleted ⊆ pieceIncidences pieces univ := by
    intro cell selected
    obtain ⟨pair, packed, within⟩ := mem_biUnion.mp selected
    obtain ⟨_, _, first, last, _, _, _, rfl⟩ := (mem_filter.mp (eligible packed)).2
    rcases mem_insert.mp within with rfl | lastOn
    · exact mem_pieceIncidences.mpr ⟨mem_univ _, first.inPiece⟩
    · obtain rfl := mem_singleton.mp lastOn
      exact mem_pieceIncidences.mpr ⟨mem_univ _, last.inPiece⟩
  refine ⟨deleted, occupied, ?_, charge.trans bound⟩
  apply hitsSixStepRepeats_of_hits_repeat_incidence_sets
  intro s on
  obtain ⟨first, last, same, different, distinct⟩ :=
    sixStepRepeatIncidenceSets_two_contacts contiguous simple (@unique) free on
  let pair : Finset (J × V) := {(first.piece, first.label), (last.piece, last.label)}
  have pairIn : pair ∈ family :=
    mem_filter.mpr ⟨mem_univ _, s, on, first, last, same, different, distinct, rfl⟩
  obtain ⟨cell, hit⟩ := hits pair pairIn
  obtain ⟨inPair, chosen⟩ := mem_inter.mp hit
  have inS : cell ∈ s := by
    rcases mem_insert.mp inPair with eq | eq
    · exact eq.symm ▸ first.inSet
    · exact (mem_singleton.mp eq).symm ▸ last.inSet
  exact ⟨cell, mem_inter.mpr ⟨inS, chosen⟩⟩

/-- At most M/5 ordered row pairs on cyclic comparison triangles
supply the cutoff-seven repair budget for any fitting consecutive cuts. -/
theorem regularization_list_frozen_full_seven_of_sparse_cyclic_triangle_row_pairs_with_cuts
    {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (cuts : Finset (PackedBoundary paths)) (cutCount : 31*cuts.card ≤ 16*p)
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (sparse : 5*(cyclicTriangleOriginalRowPairs paths).card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes (fun _ _ => rfl) cuts
  obtain ⟨deleted, occupied, hits, charge⟩ :=
    exists_six_step_hit_mask_of_cyclic_triangle_row_pairs contiguous simple (@unique) free
  have budget : (pieceIncidences (packedPathPiece indexes cuts) univ ∩ deleted).card ≤
      (∑ i, (paths i).length)/5 := by
    rw [inter_eq_right.mpr occupied]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    omega
  exact regularization_list_frozen_full_seven_of_six_step_hit_mask paths simple (@unique) free
    hn hp dense long cuts cutCount width deleted hits budget

/-- The ordinary width `floor (4M/p)` supplies the cuts and their
budget. Only the original triangle-pair count needs a separate bound. -/
theorem regularization_list_frozen_full_seven_of_sparse_cyclic_triangle_row_pairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (sparse : 5*(cyclicTriangleOriginalRowPairs paths).card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  let len (i : Fin p) := (paths i).length
  let cuts := baseRankCuts len L
  obtain ⟨positive, fit, _⟩ := four_average_width hp long
  have count := baseRankCuts_card len positive
  have cutBudget : 31*cuts.card ≤ 16*p := by
    change cuts.card ≤ M/L at count
    change 3*(M/L) ≤ p at fit
    omega
  exact regularization_list_frozen_full_seven_of_sparse_cyclic_triangle_row_pairs_with_cuts
    paths simple (@unique) free hn hp dense long cuts cutBudget
    (fun j => packedPathPiece_length simple _ cuts j positive (Subset.rfl)) sparse

/-- The same triangle-pair count gives a distinct nonempty witness
at the original averages for literal input paths. -/
theorem regularization_literal_frozen_full_seven_of_sparse_cyclic_triangle_row_pairs {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (sparse : 5*(cyclicTriangleOriginalRowPairs paths).card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_sparse_cyclic_triangle_row_pairs
        paths simple (@unique) free hn hp dense long sparse

end OnlineReachabilityPreservers
