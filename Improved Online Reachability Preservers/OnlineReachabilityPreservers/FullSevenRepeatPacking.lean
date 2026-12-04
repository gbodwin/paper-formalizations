import OnlineReachabilityPreservers.FullSevenContiguousRepair
import OnlineReachabilityPreservers.HalfSixIntervalPacking

/-! Bound the cost of incidence repair using disjoint sets of four
cells from repeated rows in actual cutoff-seven obstructions. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private def firstRepeatArc (a : Fin 3) : Fin 6 := ⟨a.val, by omega⟩
private def lastRepeatArc (a : Fin 3) : Fin 6 := ⟨a.val+3, by omega⟩

/-- The endpoint incidences of two comparisons in the two pieces of
a repeated source row. -/
def sixStepRepeatIncidences {J V : Type*} [DecidableEq J] [DecidableEq V]
    (arc : Fin 6 ↪ J) (vertex : ℕ → V) (a : Fin 3) : Finset (J × V) :=
  {(arc (firstRepeatArc a), vertex a.val), (arc (firstRepeatArc a), vertex (a.val+1)),
    (arc (lastRepeatArc a), vertex (a.val+3)), (arc (lastRepeatArc a), vertex (a.val+4))}

section Footprints

variable {I V J : Type*} [DecidableEq V] [DecidableEq J] [Fintype J] [Fintype V]

/-- Each set records only the four incidences of one repeated row in
an actual six-step obstruction. Different walks can give the same set. -/
noncomputable def sixStepRepeatIncidenceSets (paths : I → List V) (pieces : J → List V) (parent : J → I) :
    Finset (Finset (J × V)) := by
  classical
  exact univ.filter fun selected =>
    ∃ (river : J) (arc : Fin 6 ↪ J) (x y : V) (w : OtherRowWalk paths (parent river) x y 6) (a : Fin 3),
      w.row a.val = w.row (a.val+3) ∧ Before pieces river x y ∧
      (∀ j : Fin 6, parent (arc j) = w.row j.val ∧
        Before pieces (arc j) (w.vertex j.val) (w.vertex (j.val+1))) ∧
      selected = sixStepRepeatIncidences arc w.vertex a

private theorem sixStepRepeatIncidenceSets_supported {paths : I → List V} {pieces : J → List V}
    {parent : J → I} {s : Finset (J × V)}
    (on : s ∈ sixStepRepeatIncidenceSets paths pieces parent) : s ⊆ pieceIncidences pieces univ := by
  classical
  obtain ⟨_, arc, _, _, w, a, _, _, kept, rfl⟩ := (mem_filter.mp on).2
  intro incidence inside
  simp only [sixStepRepeatIncidences, mem_insert, mem_singleton] at inside
  rcases inside with rfl | rfl | rfl | rfl
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, (kept (firstRepeatArc a)).2.1⟩
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, (kept (firstRepeatArc a)).2.2.1⟩
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, (kept (lastRepeatArc a)).2.1⟩
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, (kept (lastRepeatArc a)).2.2.1⟩

/-- All four cells of a single footprint belong to one original
row, even when a competing walk repeats another row as well. -/
theorem sixStepRepeatIncidenceSets_one_parent {paths : I → List V} {pieces : J → List V}
    {parent : J → I} {s : Finset (J × V)}
    (on : s ∈ sixStepRepeatIncidenceSets paths pieces parent) :
    ∃ i, ∀ cell ∈ s, parent cell.1 = i := by
  classical
  obtain ⟨_, arc, _, _, w, a, same, _, kept, rfl⟩ := (mem_filter.mp on).2
  refine ⟨w.row a.val, ?_⟩
  intro cell inside
  simp only [sixStepRepeatIncidences, mem_insert, mem_singleton] at inside
  rcases inside with rfl | rfl | rfl | rfl
  · exact (kept (firstRepeatArc a)).1
  · exact (kept (firstRepeatArc a)).1
  · exact (kept (lastRepeatArc a)).1.trans same.symm
  · exact (kept (lastRepeatArc a)).1.trans same.symm

/-- Two distinct pieces with two distinct endpoints each give exactly
four incidence cells. -/
theorem sixStepRepeatIncidenceSets_card {paths : I → List V} {pieces : J → List V}
    {parent : J → I} {s : Finset (J × V)}
    (on : s ∈ sixStepRepeatIncidenceSets paths pieces parent) : s.card = 4 := by
  classical
  obtain ⟨_, arc, _, _, w, a, _, _, kept, rfl⟩ := (mem_filter.mp on).2
  have different : firstRepeatArc a ≠ lastRepeatArc a := by
    intro same
    have positions := congrArg Fin.val same
    change a.val = a.val+3 at positions
    omega
  have early : w.vertex a.val ≠ w.vertex (a.val+1) :=
    listBefore_ne (kept (firstRepeatArc a)).2
  have late : w.vertex (a.val+3) ≠ w.vertex (a.val+4) :=
    listBefore_ne (kept (lastRepeatArc a)).2
  have distinct := arc.injective.ne different
  unfold sixStepRepeatIncidences
  rw [card_insert_of_notMem (by simp [Prod.mk.injEq, early, distinct]),
    card_insert_of_notMem (by simp [Prod.mk.injEq, distinct]),
    card_pair (by simp [Prod.mk.injEq, late])]

/-- Hitting the four endpoints of every realized repeated-row pair
is enough to hit every actual six-step obstruction. -/
theorem hitsSixStepRepeats_of_hits_repeat_incidence_sets
    (paths : I → List V) (pieces : J → List V) (parent : J → I) (deleted : Finset (J × V))
    (hits : ∀ s ∈ sixStepRepeatIncidenceSets paths pieces parent, (s ∩ deleted).Nonempty) :
    HitsSixStepRepeats paths pieces parent deleted := by
  classical
  rintro river arc x y w ⟨a, room, same⟩ riverStep kept
  let i : Fin 3 := ⟨a, by omega⟩
  let selected := sixStepRepeatIncidences arc w.vertex i
  have included : selected ∈ sixStepRepeatIncidenceSets paths pieces parent :=
    mem_filter.mpr ⟨mem_univ _, river, arc, x, y, w, i, same, riverStep, kept, rfl⟩
  obtain ⟨incidence, hit⟩ := hits selected included
  obtain ⟨inside, chosen⟩ := mem_inter.mp hit
  change incidence ∈ sixStepRepeatIncidences arc w.vertex i at inside
  simp only [sixStepRepeatIncidences, mem_insert, mem_singleton] at inside
  right
  right
  rcases inside with rfl | rfl | rfl | rfl
  · exact ⟨firstRepeatArc i, Or.inl chosen⟩
  · exact ⟨firstRepeatArc i, Or.inr chosen⟩
  · exact ⟨lastRepeatArc i, Or.inl chosen⟩
  · exact ⟨lastRepeatArc i, Or.inr chosen⟩

/-- A packing bound gives a successful mask supported on occupied cells
of the given pieces, with at most four deletions per packed set. -/
theorem exists_six_step_hit_mask_of_repeat_packing_bound (paths : I → List V)
    (pieces : J → List V) (parent : J → I) (B : ℕ)
    (bound : ∀ packing ⊆ sixStepRepeatIncidenceSets paths pieces parent,
      (packing : Set (Finset (J × V))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ deleted ⊆ pieceIncidences pieces univ, HitsSixStepRepeats paths pieces parent deleted ∧
      deleted.card ≤ 4*B := by
  classical
  obtain ⟨packing, eligible, pairwise, _, covers, cost⟩ := exists_maximum_disjoint_pattern_packing
    (sixStepRepeatIncidenceSets paths pieces parent) 4
    (fun _ on => card_pos.mp (by rw [sixStepRepeatIncidenceSets_card on]; decide))
    (fun _ on => (sixStepRepeatIncidenceSets_card on).le)
  refine ⟨packing.biUnion id, ?_, hitsSixStepRepeats_of_hits_repeat_incidence_sets _ _ _ _ covers,
    cost.trans (Nat.mul_le_mul_left 4 (bound packing eligible pairwise))⟩
  intro cell chosen
  obtain ⟨footprint, packed, within⟩ := mem_biUnion.mp chosen
  exact sixStepRepeatIncidenceSets_supported (eligible packed) within

/-- Bounds for the families supported in individual original rows
sum to a bound for a packing of the whole family. -/
theorem repeat_packing_bound_of_row_bounds [Fintype I] (paths : I → List V)
    (pieces : J → List V) (parent : J → I) (B : I → ℕ)
    (localBound : ∀ i (packing : Finset (Finset (J × V))),
      packing ⊆ sixStepRepeatIncidenceSets paths pieces parent →
      (∀ s ∈ packing, ∀ cell ∈ s, parent cell.1 = i) →
      (packing : Set (Finset (J × V))).PairwiseDisjoint id → packing.card ≤ B i)
    (packing : Finset (Finset (J × V))) (eligible : packing ⊆ sixStepRepeatIncidenceSets paths pieces parent)
    (pairwise : (packing : Set (Finset (J × V))).PairwiseDisjoint id) :
    packing.card ≤ ∑ i, B i := by
  classical
  let rowPart (i : I) := packing.filter fun s => ∀ cell ∈ s, parent cell.1 = i
  have cover : (univ : Finset I).biUnion rowPart = packing := by
    ext s
    constructor
    · intro on
      obtain ⟨i, _, there⟩ := mem_biUnion.mp on
      exact (mem_filter.mp there).1
    · intro on
      obtain ⟨i, allIn⟩ := sixStepRepeatIncidenceSets_one_parent (eligible on)
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨on, allIn⟩⟩
  have disjoint : ((univ : Finset I) : Set I).PairwiseDisjoint rowPart := by
    intro i _ j _ different
    apply Finset.disjoint_left.mpr
    intro s left right
    have inside := (mem_filter.mp left).1
    have nonempty : s.Nonempty := card_pos.mp (by rw [sixStepRepeatIncidenceSets_card (eligible inside)]; decide)
    obtain ⟨cell, on⟩ := nonempty
    exact different (((mem_filter.mp left).2 cell on).symm.trans ((mem_filter.mp right).2 cell on))
  rw [← cover, card_biUnion disjoint]
  apply sum_le_sum
  intro i _
  exact localBound i (rowPart i) (fun _ on => eligible (mem_filter.mp on).1)
    (fun _ on => (mem_filter.mp on).2) (fun _ left _ right distinct =>
      pairwise (mem_filter.mp left).1 (mem_filter.mp right).1 distinct)

end Footprints
/-- For prescribed original-position cuts, a disjoint-footprint
packing bound supplies the deletion budget for frozen full-seven cleaning. -/
theorem regularization_list_frozen_full_seven_of_repeat_packing {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (cuts : Finset (PackedBoundary paths)) (cutCount : 31*cuts.card ≤ 16*p)
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts j).length ≤
        4*(∑ i, (paths i).length)/p)
    (packingBound : ∀ packing ⊆ sixStepRepeatIncidenceSets paths
      (packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts) (·.fst),
      (packing : Set (Finset (PackedBlockIndex cuts × Fin n))).PairwiseDisjoint id →
        20*packing.card ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let B := M/20
  let pieces := packedPathPiece (originalPackedPathRanksOfUnique paths simple (@unique)) cuts
  have bound (packing : Finset (Finset (PackedBlockIndex cuts × Fin n)))
      (inFamily : packing ⊆ sixStepRepeatIncidenceSets paths pieces (·.fst))
      (pairwise : (packing : Set (Finset (PackedBlockIndex cuts × Fin n))).PairwiseDisjoint id) :
      packing.card ≤ B := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
    simpa only [Nat.mul_comm] using packingBound packing inFamily pairwise
  obtain ⟨deleted, occupied, hits, cost⟩ :=
    exists_six_step_hit_mask_of_repeat_packing_bound paths pieces (·.fst) B bound
  have budget : (pieceIncidences pieces univ ∩ deleted).card ≤ M/5 := by
    rw [inter_eq_right.mpr occupied]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    have numeric : 20*B ≤ M := Nat.mul_div_le _ _
    omega
  exact regularization_list_frozen_full_seven_of_six_step_hit_mask paths simple (@unique) free
    hn hp dense long cuts cutCount width deleted hits budget

end OnlineReachabilityPreservers
