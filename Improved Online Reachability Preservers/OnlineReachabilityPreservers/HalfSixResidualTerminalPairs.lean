import OnlineReachabilityPreservers.DegreeReturnRankBands
import OnlineReachabilityPreservers.HalfSixIntervalPacking

/-! Incidence pairs left after the half-six degree-band deletion. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]

/-- The two incidences of the later copy of the terminal. -/
def HalfSixTerminalPattern.lateIncidences {rows : I → List V} {v : V}
    (pattern : HalfSixTerminalPattern rows v) : Finset (I × V) :=
  {(pattern.cycle 0, v), (pattern.triangle.arc 1, v)}

/-- Only raw surviving patterns whose later occurrences both miss the band
need another deletion. The incidence pairs keep the original labels. -/
noncomputable def halfSixResidualTerminalPairs (rows : I → List V) (width span : ℕ) :
    Finset (Finset (I × V)) := by
  classical
  exact univ.filter fun cells => ∃ (v : V) (pattern : HalfSixTerminalPattern rows v),
    pattern.SurvivesVertexBlocks width ∧
    span ≤ degreeOccurrenceRank rows (pattern.cycle 0) v % width ∧
    span ≤ degreeOccurrenceRank rows (pattern.triangle.arc 1) v % width ∧
    cells = pattern.lateIncidences

theorem halfSixResidualTerminalPairs_card {rows : I → List V} {width span : ℕ}
    {cells : Finset (I × V)} (member : cells ∈ halfSixResidualTerminalPairs rows width span) :
    cells.card = 2 := by
  classical
  obtain ⟨_, pattern, _, _, _, rfl⟩ := (mem_filter.mp member).2
  exact card_pair (fun eq => pattern.arc_ne_cycle 1 0 (congrArg Prod.fst eq).symm)

theorem halfSixResidualTerminalPairs_supported {rows : I → List V} {width span : ℕ}
    {cells : Finset (I × V)} (member : cells ∈ halfSixResidualTerminalPairs rows width span) :
    cells ⊆ pieceIncidences rows univ := by
  classical
  obtain ⟨_, pattern, _, _, _, rfl⟩ := (mem_filter.mp member).2
  intro cell inside
  rcases mem_insert.mp inside with rfl | last
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, pattern.outStep.1⟩
  · obtain rfl := mem_singleton.mp last
    exact mem_pieceIncidences.mpr ⟨mem_univ _, Eq.mp
      (congrArg (fun x : V => x ∈ rows (pattern.triangle.arc 1)) pattern.terminal)
      (pattern.triangle.arcStep 1).2.1⟩

/-- Combine the band with an original-incidence cover at the same copies. -/
noncomputable def degreeRankBandWithResidualMask (rows : I → List V) (width span : ℕ)
    (deleted : Finset (I × V)) : Finset (I × ListVertexBlockIndex rows width) :=
  degreeRankBandIncidences rows width span ∪
    (pieceIncidences (splitListVertices rows width) univ).filter
      (fun a => (a.1, a.2.fst) ∈ deleted)

/-- The original-incidence part of the mask adds at most the size of its
cover, since one row contains only one copy of each of its labels. -/
theorem degreeRankBandWithResidualMask_card_le (rows : I → List V) (width span : ℕ)
    (deleted : Finset (I × V)) :
    (degreeRankBandWithResidualMask rows width span deleted).card ≤
      (degreeRankBandIncidences rows width span).card + deleted.card := by
  let lift := (pieceIncidences (splitListVertices rows width) univ).filter
    (fun a => (a.1, a.2.fst) ∈ deleted)
  let forget (a : I × ListVertexBlockIndex rows width) : I × V := (a.1, a.2.fst)
  have fits : lift.image forget ⊆ deleted := by
    intro c hc
    obtain ⟨x, member, rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp member).2
  have unique : Set.InjOn forget (↑lift : Set (I × ListVertexBlockIndex rows width)) := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    change (i,x.fst) = (j,y.fst) at eq
    have sameRow : i = j := congrArg Prod.fst eq
    subst j
    have oldX : x ∈ splitListVertices rows width i := (mem_pieceIncidences.mp (mem_filter.mp hx).1).2
    have oldY : y ∈ splitListVertices rows width i := (mem_pieceIncidences.mp (mem_filter.mp hy).1).2
    obtain ⟨a,_,atX⟩ := List.mem_map.mp oldX
    obtain ⟨b,_,atY⟩ := List.mem_map.mp oldY
    have equal : a = b := Subtype.ext
      ((congrArg Sigma.fst atX).trans ((congrArg Prod.snd eq).trans (congrArg Sigma.fst atY).symm))
    rw [equal] at atX
    exact Prod.ext rfl (atX.symm.trans atY)
  change (degreeRankBandIncidences rows width span ∪ lift).card ≤ _
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    ((card_image_of_injOn unique).symm.trans_le (card_le_card fits)) _)

/-- A cover of the remaining terminal patterns can be paid on the copied
rows without moving the standard degree-block boundaries. -/
theorem halfBridgeFree_six_erase_degreeRankBands_of_residual_cover
    {rows : I → List V} (simple : ∀ i, (rows i).Nodup) {width span : ℕ}
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (deleted : Finset (I × V))
    (hits : ∀ cells ∈ halfSixResidualTerminalPairs rows width span, (cells ∩ deleted).Nonempty) :
    HalfBridgeFree (Before (erasePieceIncidences (splitListVertices rows width)
      (degreeRankBandWithResidualMask rows width span deleted))) 6 := by
  classical
  let raw := splitListVertices rows width
  let band := degreeRankBandIncidences rows width span
  let projected := (pieceIncidences raw univ).filter (fun a => (a.1, a.2.fst) ∈ deleted)
  let kept := erasePieceIncidences raw (band ∪ projected)
  apply halfFree_six_of_no_retained_terminal_pattern simple free (fun {_ _ _ _} => unique)
    (kept := kept) (fun _ => erasePieceIncidences_sublist _ _ _)
  intro v pattern survives early late _ label order _ onCycle _ onPrefix
  have retained {i} (on : late ∈ kept i) :
      span ≤ degreeOccurrenceRank rows i v % width ∧ (i,v) ∉ deleted := by
    obtain ⟨old, notRemoved⟩ := mem_erasePieceIncidences.mp on
    have cell : (i, late) ∈ pieceIncidences raw univ := mem_pieceIncidences.mpr ⟨mem_univ _, old⟩
    refine ⟨?_, ?_⟩
    · apply le_of_not_gt
      intro small
      exact notRemoved (mem_union_left _ (mem_filter.mpr ⟨cell,
        order.pos, by simpa only [label] using small⟩))
    · intro picked
      exact notRemoved (mem_union_right _ (mem_filter.mpr ⟨cell, by simpa only [label] using picked⟩))
  have cycle := retained onCycle
  have lastPrefix := retained onPrefix
  have member : pattern.lateIncidences ∈ halfSixResidualTerminalPairs rows width span :=
    mem_filter.mpr ⟨mem_univ _, v, pattern, survives, cycle.1, lastPrefix.1, rfl⟩
  obtain ⟨cell, hit⟩ := hits _ member
  obtain ⟨within, removed⟩ := mem_inter.mp hit
  rcases mem_insert.mp within with rfl | other
  · exact cycle.2 removed
  · obtain rfl := mem_singleton.mp other
    exact lastPrefix.2 removed

/-- The union of any maximum disjoint packing gives a cover of at most twice
the packing number. Only occupied original incidences are selected. -/
theorem exists_halfSixResidualTerminalPair_cover_of_packing {rows : I → List V} {width span B : ℕ}
    (bound : ∀ packing ⊆ halfSixResidualTerminalPairs rows width span,
      (packing : Set (Finset (I × V))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ deleted ⊆ pieceIncidences rows univ,
      (∀ cells ∈ halfSixResidualTerminalPairs rows width span, (cells ∩ deleted).Nonempty) ∧
      deleted.card ≤ 2*B := by
  classical
  obtain ⟨packing, inside, apart, _, hits, cost⟩ :=
    exists_maximum_disjoint_pattern_packing (halfSixResidualTerminalPairs rows width span) 2
      (fun _ on => card_pos.mp (by rw [halfSixResidualTerminalPairs_card on]; decide))
      (fun _ on => (halfSixResidualTerminalPairs_card on).le)
  refine ⟨packing.biUnion id, ?_, hits, cost.trans (Nat.mul_le_mul_left _ (bound _ inside apart))⟩
  intro cell erased
  obtain ⟨pair, picked, within⟩ := mem_biUnion.mp erased
  exact halfSixResidualTerminalPairs_supported (inside picked) within

end OnlineReachabilityPreservers
