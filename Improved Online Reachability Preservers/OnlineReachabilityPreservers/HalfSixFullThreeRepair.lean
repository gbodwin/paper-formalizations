import OnlineReachabilityPreservers.HalfSixProjection
import OnlineReachabilityPreservers.HalfSixIntervalPacking

/-! Output-average cleaning after removal of full three-bridges. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A supplied full-three-free repair retaining an `r`th of the mass
gives all four half-six caps at the witness's own averages. -/
theorem regularization_list_output_average_half_six_of_full_three_repair {n p r : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (three : BridgeFree (Before kept) 3) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (retain : (∑ i, (paths i).length) ≤ r * (∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let K := ∑ i, (kept i).length
  by_cases enough : max n p ≤ K
  · have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
    have keptFree : HalfBridgeFree (Before kept) 6 :=
      localOrderAdmissible_of_sublist (half := true) simple sub free
    obtain ⟨v, vFit, q, qFit, clean, valid, allowed, retained, upper, caps⟩ :=
      regularization_list_output_average_half_six_of_full_three kept keptSimple keptFree three hn hp
        ((le_max_left n p).trans enough) ((le_max_right n p).trans enough)
    have bound : K ≤ M := sum_le_sum fun i _ => (sub i).length_le
    exact ⟨v, vFit, q, qFit, clean, valid, allowed,
      (retain.trans (Nat.mul_le_mul_left r retained)).trans_eq (by ring), upper.trans bound, caps⟩
  · have bound : M ≤ (392 * r) * max n p := calc
      M ≤ r * K := retain
      _ ≤ r * max n p := Nat.mul_le_mul_left _ (le_of_not_ge enough)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    exact regularization_list_output_average_of_linear_mass_with_factor true hn hp dense long bound

/-- Distinct nonempty inputs also give distinct nonempty output. -/
theorem regularization_literal_output_average_half_six_of_full_three_repair {n p r : ℕ}
    (paths kept : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (three : BridgeFree (Before kept) 3) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (retain : (∑ i, (paths i).length) ≤ r * (∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, valid, allowed, retained, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := true) (retention := 392 * r) paths distinct nonempty simple free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_full_three_repair paths kept
        simple free sub three hn hp dense long retain)
  rw [show 18 * (392 * r) = 7056 * r by ring] at retained
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, valid i⟩, allowed, retained, upper, caps⟩

/-- Every full bridge of size three loses at least one endpoint incidence. -/
def FullThreeBridgeIncidenceCover {I V : Type*} [DecidableEq V]
    (paths : I → List V) (deleted : Finset (I × V)) : Prop :=
  ∀ b : Bridge (Before paths) 1, ¬ b.AvoidsDeletedIncidences deleted

/-- This cover test describes the full-three exclusion needed by the
complementary half-six repair. -/
theorem fullThreeBridgeIncidenceCover_iff_erase {I V : Type*} [LinearOrder I] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (deleted : Finset (I × V))
    (noParallel : BridgeFree (Before paths) 2) :
    FullThreeBridgeIncidenceCover paths deleted ↔ BridgeFree (Before (erasePieceIncidences paths deleted)) 3 := by
  let kept := erasePieceIncidences paths deleted
  have sub (i) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have lift {i x y} (step : Before kept i x y) : Before paths i x y :=
    listBefore_of_sublist (simple i) (sub i) step
  have survives {i x y} (step : Before paths i x y) (hx : (i, x) ∉ deleted)
      (hy : (i, y) ∉ deleted) : Before kept i x y :=
    (listBefore_sublist_iff (simple i) (sub i) (mem_erasePieceIncidences.mpr ⟨step.1, hx⟩)
      (mem_erasePieceIncidences.mpr ⟨step.2.1, hy⟩)).mpr step
  have present {i x y} (step : Before kept i x y) : (i, x) ∉ deleted ∧ (i, y) ∉ deleted :=
    ⟨(mem_erasePieceIncidences.mp step.1).2, (mem_erasePieceIncidences.mp step.2.1).2⟩
  constructor
  · intro cover j size
    refine ⟨fun bridge => ?_⟩
    let original := bridge.mapPaths id Function.injective_id (fun _ _ _ step => lift step)
    have small : j ≤ 1 := by omega
    interval_cases j
    · exact (noParallel (by decide)).false original
    · exact cover original ⟨present bridge.riverStep, fun i => present (bridge.arcStep i)⟩
  · intro free bridge survivesAll
    let remaining : Bridge (Before kept) 1 :=
      { bridge with
        riverStep := survives bridge.riverStep survivesAll.1.1 survivesAll.1.2
        arcStep := fun i => survives (bridge.arcStep i) (survivesAll.2 i).1 (survivesAll.2 i).2 }
    exact (free (by decide)).false remaining

/-- Only the two incidences of the final vertex are needed to hit a
three-bridge, one from the river and one from the last arc. -/
def fullThreeTerminalPair {I V : Type*} [DecidableEq I] [DecidableEq V]
    {paths : I → List V} (b : Bridge (Before paths) 1) : Finset (I × V) :=
  {(b.river, b.vertex 2), (b.arc 1, b.vertex 2)}

noncomputable def fullThreeTerminalPairs {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter fun cells => ∃ b : Bridge (Before paths) 1, cells = fullThreeTerminalPair b

/-- A bridge whose comparisons survive has both terminal incidences. -/
theorem disjoint_fullThreeTerminalPair_of_avoids {I V : Type*} [DecidableEq I] [DecidableEq V]
    {paths : I → List V} {b : Bridge (Before paths) 1} {deleted : Finset (I × V)}
    (allKept : b.AvoidsDeletedIncidences deleted) : Disjoint (fullThreeTerminalPair b) deleted := by
  refine disjoint_left.mpr ?_
  intro cell within erased
  change cell ∈ {(b.river, b.vertex 2), (b.arc 1, b.vertex 2)} at within
  rcases mem_insert.mp within with rfl | within
  · exact allKept.1.2 erased
  obtain rfl := mem_singleton.mp within
  exact (allKept.2 1).2 erased

/-- A subfamily of terminal pairs has an occupied hitting mask costing at
most two incidences per member of a maximum disjoint packing. -/
theorem exists_full_three_terminal_pair_mask {n p B : ℕ}
    (paths : Fin p → List (Fin n)) (family : Finset (Finset (Fin p × Fin n)))
    (eligible : family ⊆ fullThreeTerminalPairs paths)
    (bound : ∀ packing ⊆ family,
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ deleted ⊆ pieceIncidences paths univ,
      (∀ pair ∈ family, (pair ∩ deleted).Nonempty) ∧ deleted.card ≤ 2 * B := by
  classical
  have pairCard (cells : Finset (Fin p × Fin n)) (inFamily : cells ∈ family) :
      cells.card = 2 := by
    obtain ⟨b, rfl⟩ := (mem_filter.mp (eligible inFamily)).2
    exact card_pair (fun equal => b.river_ne_arc 1 (congrArg Prod.fst equal))
  obtain ⟨packing, inside, apart, _, hits, cost⟩ := exists_maximum_disjoint_pattern_packing family 2
    (fun cells on => card_pos.mp (by rw [pairCard cells on]; decide))
    (fun cells on => (pairCard cells on).le)
  refine ⟨packing.biUnion id, ?_, hits, cost.trans (Nat.mul_le_mul_left 2 (bound packing inside apart))⟩
  intro cell erased
  obtain ⟨pair, packed, within⟩ := mem_biUnion.mp erased
  obtain ⟨b, rfl⟩ := (mem_filter.mp (eligible (inside packed))).2
  change cell ∈ fullThreeTerminalPair b at within
  simp only [fullThreeTerminalPair, mem_insert, mem_singleton] at within
  rcases within with rfl | rfl
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, b.riverStep.2.1⟩
  · exact mem_pieceIncidences.mpr ⟨mem_univ _, (b.arcStep 1).2.1⟩

/-- The union of a maximum matching of terminal pairs costs at most two
incidences per matched pair and hits every full three-bridge. -/
theorem exists_full_three_bridge_cover_of_terminal_packing {n p B : ℕ}
    (paths : Fin p → List (Fin n))
    (bound : ∀ packing ⊆ fullThreeTerminalPairs paths,
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B) :
    ∃ deleted ⊆ pieceIncidences paths univ,
      FullThreeBridgeIncidenceCover paths deleted ∧ deleted.card ≤ 2 * B := by
  classical
  obtain ⟨deleted, supported, hits, cost⟩ :=
    exists_full_three_terminal_pair_mask paths _ Subset.rfl bound
  refine ⟨deleted, supported, ?_, cost⟩
  intro b allKept
  obtain ⟨cell, hit⟩ := hits (fullThreeTerminalPair b) (mem_filter.mpr ⟨mem_univ _, b, rfl⟩)
  exact (disjoint_left.mp (disjoint_fullThreeTerminalPair_of_avoids allKept) (mem_inter.mp hit).1
    (mem_inter.mp hit).2)

/-- In a half-six family, bound the matching of terminal pairs after
opposite pruning. Paying two incidences per matched pair suffices for
output-average cleaning. -/
theorem regularization_list_output_average_half_six_of_terminal_packing {n p r B : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (bound : ∀ packing ⊆ fullThreeTerminalPairs (removeOppositeIntersections paths),
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B)
    (pay : (∑ i, (paths i).length) + r * (2 * B) ≤
      r * (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have prunedFree : HalfBridgeFree (Before pruned) 6 := removeOppositeIntersections_halfFree simple free
  have two : BridgeFree (Before pruned) 2 := by
    intro j size
    have zero : j = 0 := by omega
    subst j
    exact ⟨fun b => no_parallel_list_steps prunedFree (by decide) (b.river_ne_arc 0)
      b.riverStep (b.arcStep 0)⟩
  obtain ⟨deleted, _, cover, cost⟩ := exists_full_three_bridge_cover_of_terminal_packing pruned bound
  let kept := erasePieceIncidences pruned deleted
  have three : BridgeFree (Before kept) 3 :=
    (fullThreeBridgeIncidenceCover_iff_erase pruned prunedSimple deleted two).mp cover
  have mass : (∑ i, (kept i).length) + (pieceIncidences pruned univ ∩ deleted).card =
      ∑ i, (pruned i).length := erasePieceIncidences_mass_add_loss prunedSimple univ deleted
  have erased : (pieceIncidences pruned univ ∩ deleted).card ≤ 2 * B :=
    (card_le_card inter_subset_right).trans cost
  have retained : (∑ i, (paths i).length) ≤ r * (∑ i, (kept i).length) := by
    change _ + _ ≤ r * (∑ i, (pruned i).length) at pay
    rw [← mass, Nat.mul_add] at pay
    have charged := Nat.mul_le_mul_left r erased
    omega
  exact regularization_list_output_average_half_six_of_full_three_repair paths kept simple free
    (fun i => (erasePieceIncidences_sublist pruned deleted i).trans
      (removeOppositeIntersections_sublist paths i)) three hn hp dense long retained

/-- The terminal packing criterion gives distinct nonempty output from
distinct nonempty input. -/
theorem regularization_literal_output_average_half_six_of_terminal_packing {n p r B : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (bound : ∀ packing ⊆ fullThreeTerminalPairs (removeOppositeIntersections paths),
      (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id → packing.card ≤ B)
    (pay : (∑ i, (paths i).length) + r * (2 * B) ≤
      r * (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, valid, allowed, retained, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := true) (retention := 392 * r) paths distinct nonempty simple free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_terminal_packing paths simple free
        hn hp dense long bound pay)
  rw [show 18 * (392 * r) = 7056 * r by ring] at retained
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, valid i⟩, allowed, retained, upper, caps⟩

end OnlineReachabilityPreservers
