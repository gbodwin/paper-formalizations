import OnlineReachabilityPreservers.DegreeReturnRankBands
import OnlineReachabilityPreservers.FullReturnBoundaryCover
import OnlineReachabilityPreservers.FullSevenSplitTriangleCover

/-! Repair half-six width splits at the original occurrence ranks and
path positions, using one deletion mask for each kind of boundary. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

/-- For half cutoff six, the two-step span test only has to cover
returns whose interval is used by an original three-bridge. -/
def CrossedTwoStepIntervalRankSpanLE (rows : I → List V) (width span : ℕ) : Prop :=
  ∀ ⦃i j a c : ListBlockIndex rows width⦄ ⦃x y z : V⦄, i ≠ j → i.fst = j.fst →
    i.fst ≠ a.fst → i.fst ≠ c.fst → a.fst ≠ c.fst →
    x ∈ splitListPaths rows width i → y ∈ splitListPaths rows width j → Before rows i.fst y x →
    Before (splitListPaths rows width) a x z → Before (splitListPaths rows width) c z y →
    (∃ b : Bridge (Before rows) 1, b.UsesReturnInterval i.fst y x) →
    (rows i.fst).idxOf x ≤ (rows i.fst).idxOf y + span

/-- Keep the original block index even when incidence deletion changes
its parent's kept list and the lengths of earlier blocks. -/
noncomputable def eraseParentThenRightBands (rows : I → List V) (width span : ℕ)
    (removed : Finset (I × V)) : ListBlockIndex rows width → List V :=
  erasePieceIncidences (splitListPaths rows width)
    (liftOriginalIncidenceMask (splitListPaths rows width) (·.fst) removed ∪ widthBoundaryIncidences rows width span)

/-- After an arbitrary safe repair on copied parents, the crossed-cut
rank tests still apply with their original ranks and block boundaries. -/
theorem halfBridgeFree_six_eraseParentThenRightBands
    {rows : I → List V} (simple : ∀ i, (rows i).Nodup) {width span : ℕ}
    (positive : 0 < width) (removed : Finset (I × V))
    (free : HalfBridgeFree (Before (erasePieceIncidences rows removed)) 6)
    (opposite : CrossedWidthReturnSpanLE rows width 1 span)
    (interval : CrossedTwoStepIntervalRankSpanLE rows width span) :
    HalfBridgeFree (Before (eraseParentThenRightBands rows width span removed)) 6 := by
  let parents := erasePieceIncidences rows removed
  let raw := splitListPaths rows width
  let bands := widthBoundaryIncidences rows width span
  let rightOnly := erasePieceIncidences raw bands
  let combined := liftOriginalIncidenceMask (splitListPaths rows width) (·.fst) removed ∪ bands
  let kept := eraseParentThenRightBands rows width span removed
  let parent : ListBlockIndex rows width → I := Sigma.fst
  have rawSimple (i : ListBlockIndex rows width) : (raw i).Nodup := List.filter_sublist.nodup (simple i.fst)
  have retained {i x} (present : x ∈ kept i) : x ∈ raw i := (mem_erasePieceIncidences.mp present).1
  have rawStep {i x y} (step : Before kept i x y) : Before raw i x y :=
    listBefore_of_sublist (rawSimple i) (erasePieceIncidences_sublist raw combined i) step
  have retainedParent {i x} (on : x ∈ kept i) : x ∈ parents (parent i) := by
    refine mem_erasePieceIncidences.mpr ⟨List.filter_sublist.subset (retained on),?_⟩
    intro lost
    apply (mem_erasePieceIncidences.mp on).2
    exact mem_union_left _ (mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,retained on⟩,lost⟩)
  have retainedInBand {i x} (present : x ∈ kept i) : x ∈ rightOnly i := by
    exact mem_erasePieceIncidences.mpr ⟨retained present,fun lost =>
      (mem_erasePieceIncidences.mp present).2 (mem_union_right _ lost)⟩
  have rawParentStep {i x y} (step : Before raw i x y) : Before rows (parent i) x y :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple i.fst) List.filter_sublist step
  have keptParentStep {i x y} (step : Before kept i x y) : Before parents (parent i) x y :=
    (listBefore_sublist_iff (paths := rows) (cut := parents) (simple i.fst)
      (erasePieceIncidences_sublist rows removed i.fst) (retainedParent step.1) (retainedParent step.2.1)).mpr
      (rawParentStep (rawStep step))
  have liftParent {i x y} (step : Before parents i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (erasePieceIncidences_sublist rows removed i) step
  have liftBand {i x y} (step : Before kept i x y) : Before rightOnly i x y :=
    (listBefore_sublist_iff (paths := raw) (cut := rightOnly) (rawSimple i)
      (erasePieceIncidences_sublist raw bands i) (retainedInBand step.1) (retainedInBand step.2.1)).mpr (rawStep step)
  have one : NoCrossedParentReturnUpTo rows rightOnly parent 1 :=
    (noCrossedParentReturnUpTo_erasePieceIncidences_iff rawSimple bands).mpr
      (widthBoundaryIncidences_covers_short_span rows positive opposite)
  have together {i j q x y} (same : parent i = parent j) (other : parent i ≠ parent q)
      (outward : Before parents (parent i) x y) (back : Before kept q y x)
      (first : x ∈ kept i) (last : y ∈ kept j) : i = j := by
    by_contra different
    change i.fst = j.fst at same
    have across : j.fst ≠ q.fst := by rw [← same]; exact other
    have forward : Before rows j.fst x y := by rw [← same]; exact liftParent outward
    exact one (fun eq => different eq.symm) same.symm le_rfl ![y,x] ![q]
      (fun t => by fin_cases t; exact across) (fun _ _ _ => Subsingleton.elim _ _)
      (retainedInBand last) (retainedInBand first) forward (fun t => by fin_cases t; exact liftBand back)
  have separated {i j} (ne : i ≠ j) (same : parent i = parent j) :
      (∀ {x y}, x ∈ kept i → y ∈ kept j → Before parents (parent i) x y) ∨
      (∀ {x y}, x ∈ kept i → y ∈ kept j → Before parents (parent i) y x) := by
    change i.fst = j.fst at same
    rcases contiguousBlocks_separated (paths := rows) ne same with before | after
    · exact Or.inl fun x y => (listBefore_sublist_iff (paths := rows) (cut := parents) (simple i.fst)
        (erasePieceIncidences_sublist rows removed i.fst) (retainedParent x) (by rw [same]; exact retainedParent y)).mpr
        (before (retained x) (retained y))
    · exact Or.inr fun x y => (listBefore_sublist_iff (paths := rows) (cut := parents) (simple i.fst)
        (erasePieceIncidences_sublist rows removed i.fst) (by rw [same]; exact retainedParent y) (retainedParent x)).mpr
        (after (retained x) (retained y))
  have safe : NoCrossedTwoStepReturnWithThreeInterval parents kept parent := by
    intro i j a c x y z ne same otherA otherC distinct first last reverse inA inC used
    obtain ⟨b,uses⟩ := used
    let old := b.mapPaths id Function.injective_id (fun _ _ _ step => liftParent step)
    have usedOld : old.UsesReturnInterval (parent i) y x := by
      rcases uses with ⟨t,own,left,right⟩ | ⟨own,left,middle,right⟩
      · exact Or.inl ⟨t,own,liftParent left,liftParent right⟩
      · exact Or.inr ⟨own,liftParent left,liftParent middle,liftParent right⟩
    have spanBound := interval ne same otherA otherC distinct (retained first) (retained last)
      (liftParent reverse) (rawStep inA) (rawStep inC) ⟨old,usedOld⟩
    exact (mem_erasePieceIncidences.mp (retainedInBand first)).2
      (mem_widthBoundaryIncidences_of_parent_span rows positive ne same (retained first) (retained last)
        (liftParent reverse) spanBound)
  exact free.split_list_paths_six_of_no_crossed_two_step_with_three_interval parent
    (block_parent_mono (fun i => (rows i).toFinset) width) (fun {_ _ _} => keptParentStep)
    (fun {_ _ _} ne same u v => splitListPaths_disjoint ne same (retained u) (retained v))
    (fun {_ _ _ _ _} => together) (fun {_ _} => separated) safe

/-- Use both occurrence bands and path bands while keeping the original
indices of the width-split system. -/
noncomputable def twoRankBandPieces (rows : I → List V) (D L degreeSpan pathSpan : ℕ) :=
  eraseParentThenRightBands (splitListVertices rows D) L pathSpan
    (degreeRankBandIncidences rows D degreeSpan)

theorem twoRankBandPieces_sublist (rows : I → List V) (D L degreeSpan pathSpan : ℕ) (i) :
    (twoRankBandPieces rows D L degreeSpan pathSpan i).Sublist (listRegularizedPaths rows D L i) :=
  erasePieceIncidences_sublist _ _ i

/-- Half-six preservation with both kinds of band deletion. Each test
is performed on the original cuts of its respective axis. -/
theorem halfBridgeFree_six_twoRankBandPieces
    {rows : I → List V} (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    {D L degreeSpan pathSpan : ℕ} (posD : 0 < D) (posL : 0 < L)
    (terminals : ShortCopiedReturnDegreeSpanLE rows D 3 degreeSpan)
    (opposite : CrossedWidthReturnSpanLE (splitListVertices rows D) L 1 pathSpan)
    (interval : CrossedTwoStepIntervalRankSpanLE (splitListVertices rows D) L pathSpan) :
    HalfBridgeFree (Before (twoRankBandPieces rows D L degreeSpan pathSpan)) 6 :=
  halfBridgeFree_six_eraseParentThenRightBands (fun i => splitListVertices_simple rows D i (simple i))
    posL _ (halfBridgeFree_erase_degreeRankBands simple posD free terminals) opposite interval

/-- Paying at most one thirty-second of the mass on each axis gives the
same retention bound as a single band of at most one sixteenth. -/
theorem twoRankBandPieces_mass {rows : I → List V} (simple : ∀ i, (rows i).Nodup)
    {D L degreeSpan pathSpan : ℕ} (posD : 0 < D) (posL : 0 < L)
    (degreeWidth : 32*degreeSpan ≤ D) (pathWidth : 32*pathSpan ≤ L) :
    15*(∑ i, (rows i).length) ≤ 16*(∑ i, (twoRankBandPieces rows D L degreeSpan pathSpan i).length) := by
  let M := ∑ i, (rows i).length
  let copies := splitListVertices rows D
  let raw := listRegularizedPaths rows D L
  let degreeRemoved := degreeRankBandIncidences rows D degreeSpan
  let pathRemoved := widthBoundaryIncidences copies L pathSpan
  let deleted := liftOriginalIncidenceMask (splitListPaths copies L) (·.fst) degreeRemoved ∪ pathRemoved
  have cap {width span c : ℕ} (pos : 0 < width) (fit : 32*span ≤ width)
      (count : width*c ≤ span*M) : 32*c ≤ M := by
    apply (Nat.mul_le_mul_left_iff pos).mp
    calc
      _ = 32*(width*c) := by ring
      _ ≤ 32*(span*M) := Nat.mul_le_mul_left _ count
      _ = (32*span)*M := by ring
      _ ≤ width*M := Nat.mul_le_mul_right _ fit
  have copyMass : (∑ i, (copies i).length) = M :=
    sum_congr rfl (fun i _ => splitListVertices_length rows D i)
  have dBound : 32*degreeRemoved.card ≤ M :=
    cap posD degreeWidth (degreeRankBandIncidences_width_mul_card rows D degreeSpan)
  have iBound : 32*pathRemoved.card ≤ M :=
    (widthBoundaryIncidences_scaled_mass copies (fun i => splitListVertices_simple rows D i (simple i))
      pathWidth).trans_eq copyMass
  have maskCount := liftOriginalIncidenceMask_card_le
    (splitListPaths_disjointContiguousPieces copies L) degreeRemoved
  have combined : deleted.card ≤ degreeRemoved.card + pathRemoved.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right maskCount _)
  have upper : (pieceIncidences raw univ ∩ deleted).card ≤ deleted.card := card_le_card inter_subset_right
  have count := erasePieceIncidences_mass_add_loss (listRegularizedPaths_simple rows simple D L) univ deleted
  rw [(regularization_list_mass_caps rows simple D L posD posL).1] at count
  change (∑ i, (twoRankBandPieces rows D L degreeSpan pathSpan i).length) +
    (pieceIncidences raw univ ∩ deleted).card = M at count
  change 15*M ≤ 16*(∑ i, (twoRankBandPieces rows D L degreeSpan pathSpan i).length)
  omega

/-- With narrow occurrence and path bands, the half-six repair fits
the two original budgets and attains the original-average caps. -/
theorem regularization_list_frozen_half_six_of_rank_bands {n p degreeSpan pathSpan : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (degreeWidth : 32*degreeSpan ≤ 4*(∑ i, (rows i).length)/n)
    (pathWidth : 32*pathSpan ≤ 4*(∑ i, (rows i).length)/p)
    (terminals : ShortCopiedReturnDegreeSpanLE rows (4*(∑ i, (rows i).length)/n) 3 degreeSpan)
    (opposite : let M := ∑ i, (rows i).length
      CrossedWidthReturnSpanLE (splitListVertices rows (4*M/n)) (4*M/p) 1 pathSpan)
    (interval : let M := ∑ i, (rows i).length
      CrossedTwoStepIntervalRankSpanLE (splitListVertices rows (4*M/n)) (4*M/p) pathSpan) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 37*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let D := 4*M/n
  let L := 4*M/p
  let kept := twoRankBandPieces rows D L degreeSpan pathSpan
  have posD : 0 < D := (four_average_width hn dense).1
  have posL : 0 < L := (four_average_width hp long).1
  have keptFree : HalfBridgeFree (Before kept) 6 :=
    halfBridgeFree_six_twoRankBandPieces simple free posD posL terminals opposite interval
  have keptMass : 15*M ≤ 16*(∑ i, (kept i).length) :=
    twoRankBandPieces_mass simple posD posL degreeWidth pathWidth
  have enough : 8*(37+2)*M ≤ 9*37*(∑ i, (kept i).length) := by omega
  exact regularization_list_frozen_after_width_sublists_of_mass (half := true) rows simple
    (twoRankBandPieces_sublist rows D L degreeSpan pathSpan) keptFree hn hp dense long le_rfl enough

/-- With unique intersections the degree test needs only the terminal
patterns of surviving copies. The row tests remain at the original
boundaries of the copied rows. -/
theorem halfBridgeFree_six_twoRankBandPieces_of_terminal_spans
    {rows : I → List V} (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {D L degreeSpan pathSpan : ℕ} (posD : 0 < D) (posL : 0 < L)
    (terminals : SurvivingHalfSixTerminalRankSpanLE rows D degreeSpan)
    (opposite : CrossedWidthReturnSpanLE (splitListVertices rows D) L 1 pathSpan)
    (interval : CrossedTwoStepIntervalRankSpanLE (splitListVertices rows D) L pathSpan) :
    HalfBridgeFree (Before (twoRankBandPieces rows D L degreeSpan pathSpan)) 6 :=
  halfBridgeFree_six_eraseParentThenRightBands (fun i => splitListVertices_simple rows D i (simple i))
    posL _ (halfBridgeFree_six_erase_degreeRankBands_of_terminal_spans simple posD free
      (fun {_ _ _ _} => unique) terminals) opposite interval

end OnlineReachabilityPreservers
