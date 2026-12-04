import OnlineReachabilityPreservers.HalfFiveReciprocalDegreeTwoCleaning
import OnlineReachabilityPreservers.HalfFiveOmittedTileAudit

/-! Combine selections that correlate the choices on opposite components. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

/-- At a retained vertex, count only retained neighbors whose reciprocal
edge also has both endpoints retained. -/
def HasReciprocalDegreeAtMostOne {V : Type*} {G : SimpleGraph V}
    (mate : G.Dart → G.Dart) (kept : Finset V) : Prop :=
  ∀ d e : G.Dart, d.fst = e.fst →
    d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
    (mate d).fst ∈ kept → (mate d).snd ∈ kept →
    (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd

/-- Select within blocks closed under both edges and their reciprocal
edges. A block may coordinate several components in one mask. -/
theorem exists_large_reciprocal_selection_of_blocks {V C : Type*} [Fintype V] [Fintype C]
    {G : SimpleGraph V} (mate : G.Dart → G.Dart) (owner : V → C)
    (closed : ∀ d : G.Dart, owner d.snd = owner d.fst ∧ owner (mate d).fst = owner d.fst)
    (certified : ∀ c : C, ∃ kept : Finset V, (∀ x ∈ kept, owner x = c) ∧
      3 * ((univ : Finset V).filter (fun x => owner x = c)).card ≤ 5 * kept.card ∧
      HasReciprocalDegreeAtMostOne mate kept) :
    ∃ kept : Finset V, 3 * Fintype.card V ≤ 5 * kept.card ∧
      HasReciprocalDegreeAtMostOne mate kept := by
  choose masks inside budget safe using certified
  let kept := univ.biUnion masks
  have locate {x : V} (on : x ∈ kept) : x ∈ masks (owner x) := by
    obtain ⟨c, _, member⟩ := mem_biUnion.mp on
    exact (inside c x member).symm ▸ member
  have total : Fintype.card V = ∑ c : C, ((univ : Finset V).filter (fun x => owner x = c)).card := by
    simpa only [card_univ] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset C))
        (f := owner) (fun _ _ => mem_univ _))
  have selected : kept.card = ∑ c, (masks c).card := by
    apply card_biUnion
    intro a _ b _ apart
    exact disjoint_left.mpr fun x onA onB =>
      apart ((inside a x onA).symm.trans (inside b x onB))
  refine ⟨kept, ?_, ?_⟩
  · rw [total, selected, mul_sum, mul_sum]
    exact sum_le_sum fun c _ => budget c
  · intro d e same onRoot onD onE onMD1 onMD2 onME1 onME2
    have sameOwner : owner e.fst = owner d.fst := congrArg owner same.symm
    have right d := (closed (mate d)).1.trans (closed d).2
    exact safe (owner d.fst) d e same (locate onRoot)
      ((closed d).1 ▸ locate onD) (((closed e).1.trans sameOwner) ▸ locate onE)
      ((closed d).2 ▸ locate onMD1) (right d ▸ locate onMD2)
      (((closed e).2.trans sameOwner) ▸ locate onME1) (((right e).trans sameOwner) ▸ locate onME2)

local notation "Before" => SourceAudit.BeforeIn

/-- A reciprocal edge can survive a sublist selection only if its two
opposite comparisons are both present in the restricted rows. -/
theorem reciprocalDegreeOne_of_sublist_rowOpposite_degree_one {V : Type*}
    [Fintype V] [LinearOrder V] {p : ℕ}
    {rows restricted : Fin p → List V} {marked : Fin p → V → Option (Fin p)}
    (free : HalfBridgeFree (Before rows) 2) (compatible : MarkedOppositeCohorts rows marked)
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (restricted i).Sublist (rows i))
    (kept : Finset (ResidualRowIncidence rows marked))
    (inside : ∀ a ∈ kept, a.val.2 ∈ restricted a.val.1)
    (degreeOne : ∀ i {x y z}, (rowOppositeGraph restricted i).Adj x y →
      (rowOppositeGraph restricted i).Adj x z → y = z) :
    HasReciprocalDegreeAtMostOne (residualIncidenceMate free compatible) kept := by
  let mate := residualIncidenceMate free compatible
  let G := residualIncidenceGraph rows marked
  have survives (d : G.Dart) (dStart : d.fst ∈ kept) (dEnd : d.snd ∈ kept)
      (mStart : (mate d).fst ∈ kept) (mEnd : (mate d).snd ∈ kept) :
      (rowOppositeGraph restricted d.fst.val.1).Adj d.fst.val.2 d.snd.val.2 := by
    let m := mate d
    have mateData := residualIncidenceMate_spec free compatible d
    have originStart := inside d.fst dStart
    have originEnd : d.snd.val.2 ∈ restricted d.fst.val.1 := by
      rw [d.adj.1]
      exact inside d.snd dEnd
    have otherStart : d.fst.val.2 ∈ restricted m.fst.val.1 := by
      rw [← mateData.2.2.1]
      exact inside m.fst mStart
    have otherEnd : d.snd.val.2 ∈ restricted m.fst.val.1 := by
      rw [← mateData.2.2.2, m.adj.1]
      exact inside m.snd mEnd
    have keepOrder {i x y} (xOn : x ∈ restricted i) (yOn : y ∈ restricted i)
        (edge : Before rows i x y) : Before restricted i x y :=
      (listBefore_sublist_iff (simple i) (sub i) xOn yOn).mpr edge
    rcases mateData.2.1 with forward | backward
    · exact ⟨m.fst.val.1, Or.inl ⟨keepOrder originStart originEnd forward.1,
        keepOrder otherEnd otherStart forward.2⟩⟩
    · exact ⟨m.fst.val.1, Or.inr ⟨keepOrder otherStart otherEnd backward.1,
        keepOrder originEnd originStart backward.2⟩⟩
  intro d e same onRoot onD onE onMD1 onMD2 onME1 onME2
  have dEdge := survives d onRoot onD onMD1 onMD2
  have eEdge := survives e (same ▸ onRoot) onE onME1 onME2
  rw [← same] at eEdge
  exact Subtype.ext (Prod.ext (d.adj.1.symm.trans (congrArg (fun x => x.val.1) same |>.trans e.adj.1))
    (degreeOne _ dEdge eEdge))

/-- A block certificate for the actual residual incidence graph. -/
def ResidualReciprocalBlocks {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {rows : Fin p → List V} {marked : Fin p → V → Option (Fin p)}
    (free : HalfBridgeFree (Before rows) 2) (compatible : MarkedOppositeCohorts rows marked)
    {C : Type*} (owner : ResidualRowIncidence rows marked → C) : Prop :=
  let graph := residualIncidenceGraph rows marked
  let mate := residualIncidenceMate free compatible
  (∀ d : graph.Dart, owner d.snd = owner d.fst ∧ owner (mate d).fst = owner d.fst) ∧
  ∀ c : C, ∃ kept : Finset (ResidualRowIncidence rows marked), (∀ x ∈ kept, owner x = c) ∧
    3 * (univ.filter (fun x => owner x = c)).card ≤ 5 * kept.card ∧
    HasReciprocalDegreeAtMostOne mate kept

/-- Blocks of the actual residual incidence graph yield original-average
half-five cleaning with the same three-fifths intermediate retention. -/
theorem regularization_list_frozen_half_five_of_reciprocal_blocks {n p : ℕ} {C : Type*} [Fintype C]
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (owner : ResidualRowIncidence rows marked → C)
    (blocks : ResidualReciprocalBlocks (fun _ h => free (h.trans (by decide : 2 ≤ 5))) compatible owner)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (h.trans (by decide))
  let two : HalfBridgeFree (Before rows) 2 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept, sub, _, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_of_reciprocal_selection rows simple four marked compatible
      (exists_large_reciprocal_selection_of_blocks
        (residualIncidenceMate two compatible) owner blocks.1 blocks.2)
  exact regularization_list_frozen_half_five_of_large_partner_sublists rows simple free
    ⟨kept, sub, unique, mass⟩ hn hp dense long

/-- The block formulation also applies to distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_five_of_reciprocal_blocks {n p : ℕ} {C : Type*} [Fintype C]
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (owner : ResidualRowIncidence rows marked → C)
    (blocks : ResidualReciprocalBlocks (fun _ h => free (h.trans (by decide : 2 ≤ 5))) compatible owner)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, lower, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_reciprocal_blocks
        rows (fun i => (valid i).2) free marked compatible owner blocks hn hp dense long)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, lower, upper, caps⟩

namespace SourceAudit

/-- Keep both early rows and an internal pair of the last row. -/
def omittedTileJointRows : Fin 3 → List (Fin 5) :=
  ![[4, 0], [0, 4, 1, 2, 3], [2, 1]]

private theorem omittedTileJointRows_sub (i : Fin 3) :
    (omittedTileJointRows i).Sublist (omittedTileRows i) := by fin_cases i <;> decide

theorem omittedTileJointRows_mass : ∑ i, (omittedTileJointRows i).length = 9 := by
  decide +kernel

local instance omittedTileBlockBeforeDecidable {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

local instance omittedTileBlockOppositeDecidable (rows : Fin 3 → List (Fin 5)) (i : Fin 3) (x y : Fin 5) :
    Decidable ((rowOppositeGraph rows i).Adj x y) := by
  change Decidable (∃ j : Fin 3, _)
  infer_instance

private theorem omittedTileJointRows_degree_one :
    ∀ (i : Fin 3) (x y z : Fin 5), (rowOppositeGraph omittedTileJointRows i).Adj x y →
      (rowOppositeGraph omittedTileJointRows i).Adj x z → y = z := by
  decide +kernel

/-- The joint mask retains a raw conflict on the middle row. Its
unwanted reciprocal edges were removed by the mask on the last row. -/
theorem omittedTileJointRows_middle_not_raw_safe :
    ¬ HasAtMostOneNeighbor (rowOppositeGraph omittedTileRows 1).Adj (omittedTileJointRows 1).toFinset := by
  intro safe
  have same : (1 : Fin 5) = 4 :=
    safe (show (0 : Fin 5) ∈ (omittedTileJointRows 1).toFinset by decide)
      (show (1 : Fin 5) ∈ (omittedTileJointRows 1).toFinset by decide)
      (show (4 : Fin 5) ∈ (omittedTileJointRows 1).toFinset by decide)
      (Or.inl (show (rowOppositeGraph omittedTileRows 1).Adj 0 1 by decide))
      (Or.inl (show (rowOppositeGraph omittedTileRows 1).Adj 0 4 by decide))
  exact (by decide : (1 : Fin 5) ≠ 4) same

private theorem omittedTileTrivialMarks : MarkedOppositeCohorts omittedTileRows (fun _ _ => none) := by
  intro i j x y forward backward
  exact Or.inl ⟨rfl, rfl, rfl, rfl⟩

private abbrev TileIncidence := ResidualRowIncidence omittedTileRows (fun _ _ => none)

private theorem omittedTile_incidence_count_of_sublist (restricted : Fin 3 → List (Fin 5))
    (sub : ∀ i, (restricted i).Sublist (omittedTileRows i)) :
    ((univ : Finset TileIncidence).filter (fun a => a.val.2 ∈ restricted a.val.1)).card =
      ∑ i, (restricted i).length := by
  let select := (univ : Finset TileIncidence).filter (fun a => a.val.2 ∈ restricted a.val.1)
  let label : TileIncidence ↪ Fin 3 × Fin 5 := ⟨fun a => a.val, fun _ _ eq => Subtype.ext eq⟩
  have selected : select.map label = pieceIncidences restricted univ := by
    ext a
    constructor
    · intro on
      obtain ⟨v, hv, rfl⟩ := mem_map.mp on
      exact mem_pieceIncidences.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
    · intro on
      have listed := (mem_pieceIncidences.mp on).2
      exact mem_map.mpr ⟨⟨a, (sub a.1).subset listed, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, listed⟩, rfl⟩
  change select.card = _
  calc
    _ = (select.map label).card := (card_map label).symm
    _ = (pieceIncidences restricted univ).card := congrArg Finset.card selected
    _ = _ := pieceIncidences_card (fun i => (sub i).nodup (omittedTile_valid.2 i).2) univ

/-- One joint block on the three actual rows has a reciprocal degree-one
selection retaining nine of its eleven incidences. -/
theorem omittedTile_reciprocal_block :
    ∃ kept : Finset TileIncidence, kept.card = 9 ∧
      3 * Fintype.card TileIncidence ≤ 5 * kept.card ∧
      HasReciprocalDegreeAtMostOne (residualIncidenceMate (omittedTileRows_halfFree 2) omittedTileTrivialMarks) kept := by
  let kept := (univ : Finset TileIncidence).filter (fun a => a.val.2 ∈ omittedTileJointRows a.val.1)
  have chosen : kept.card = 9 :=
    (omittedTile_incidence_count_of_sublist omittedTileJointRows omittedTileJointRows_sub).trans
      omittedTileJointRows_mass
  have total : Fintype.card TileIncidence = 11 := by
    have count := omittedTile_incidence_count_of_sublist omittedTileRows (fun i => List.Sublist.refl _)
    have whole : (univ : Finset TileIncidence).filter (fun a => a.val.2 ∈ omittedTileRows a.val.1) = univ :=
      filter_eq_self.mpr fun a _ => a.property.1
    rw [whole, card_univ, omittedTile_mass] at count
    exact count
  refine ⟨kept, chosen, by rw [total, chosen]; decide, ?_⟩
  exact reciprocalDegreeOne_of_sublist_rowOpposite_degree_one (omittedTileRows_halfFree 2)
    omittedTileTrivialMarks (fun i => (omittedTile_valid.2 i).2) omittedTileJointRows_sub kept
    (fun _ on => (mem_filter.mp on).2) (fun i {_ _ _} => omittedTileJointRows_degree_one i _ _ _)

/-- This tile is a concrete block certificate even though its last row
fails all three separate local mask conditions. -/
theorem omittedTile_reciprocal_blocks :
    ResidualReciprocalBlocks (omittedTileRows_halfFree 2) omittedTileTrivialMarks (fun _ => ()) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro c
  cases c
  obtain ⟨kept, _, mass, safe⟩ := omittedTile_reciprocal_block
  exact ⟨kept, fun _ _ => rfl, by simpa using mass, safe⟩

end SourceAudit
end OnlineReachabilityPreservers
