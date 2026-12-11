import OnlineReachabilityPreservers.HalfSixShiftedReflectionSelectedGraphDebit

namespace OnlineReachabilityPreservers

open Finset
open SimpleGraph
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- Opposite row pairs with a comparison shorter than the block width
on at least one of the two rows. -/
def halfSixShortOppositeGraph {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ) : SimpleGraph (Fin r) where
  Adj i j := i ≠ j ∧ ∃ x y, Before rows i x y ∧ Before rows j y x ∧
    ((rows i).idxOf y - (rows i).idxOf x < L ∨ (rows j).idxOf x - (rows j).idxOf y < L)
  symm := ⟨fun _ _ ⟨apart, x, y, first, second, short⟩ => ⟨apart.symm, y, x, second, first, short.symm⟩⟩
  loopless := ⟨fun _ on => on.1 rfl⟩

/-- Unselected pairs in the short-opposite graph have zero phase
charge, because their reverse crosses at every phase. -/
theorem halfSixMarginalDebit_eq_zero_outside_shortGraph {n r L : ℕ} (rows : Fin r → List (Fin n))
    {pair : Fin r × Fin r × Fin n × Fin n} (opposites : pair ∈ halfSixSignedOppositeCases rows)
    (outside : ¬ (halfSixShortOppositeGraph rows L).Adj pair.1 pair.2.1) :
    halfSixOppositePairMarginalDebit rows L pair = 0 := by
  obtain ⟨i, j, x, y⟩ := pair
  obtain ⟨apart, first, second⟩ := (mem_filter.mp opposites).2
  have wide : L ≤ (rows j).idxOf x - (rows j).idxOf y :=
    Nat.not_lt.mp (fun short => outside ⟨apart, x, y, first, second, Or.inr short⟩)
  dsimp only [halfSixOppositePairMarginalDebit]
  simp only [min_eq_left wide, Nat.sub_self, min_eq_right (Nat.zero_le _)]

/-- Selecting the graph of short opposite comparisons leaves only
the two bands and the long protected corner charges. -/
theorem halfSixSelectedGraphRepairDebit_shortGraph {n r : ℕ} (rows : Fin r → List (Fin n))
    (L T span : ℕ) :
    halfSixSelectedGraphRepairDebit rows (halfSixShortOppositeGraph rows L) L T span =
      (∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
        halfSixSignedLongCornerDebit rows L span + min L (2 * T) * (∑ i, (rows i).length) := by
  unfold halfSixSelectedGraphRepairDebit
  have outside :
      (∑ pair ∈ (halfSixSignedOppositeCases rows).filter (fun e => ¬ (halfSixShortOppositeGraph rows L).Adj e.1 e.2.1),
        halfSixOppositePairMarginalDebit rows L pair) = 0 := by
    apply sum_eq_zero
    intro pair hit
    obtain ⟨case, unselected⟩ := mem_filter.mp hit
    exact halfSixMarginalDebit_eq_zero_outside_shortGraph rows case unselected
  rw [outside, Nat.add_zero]

/-- Only the graph of short opposite comparisons needs to be a
forest. Long opposite comparisons can be left outside the phase
assignment at zero extra charge. -/
theorem regularization_list_output_average_half_six_of_short_opposite_forest
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L) (T span : ℕ)
    (acyclic : (halfSixShortOppositeGraph rows L).IsAcyclic)
    (center : Fin r → Fin r → ℕ)
    (symmetric : ∀ i j, (halfSixShortOppositeGraph rows L).Adj i j → center i j = center j i)
    (near : ∀ i j, (halfSixShortOppositeGraph rows L).Adj i j → ∀ x, x ∈ rows i → x ∈ rows j →
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := (∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
        halfSixSignedLongCornerDebit rows L span + min L (2 * T) * M
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_selected_forest_debit rows simple half positive
    (halfSixShortOppositeGraph rows L) acyclic T span center symmetric near rowSupport mass degree
  rw [halfSixSelectedGraphRepairDebit_shortGraph]
  exact debit

/-- Pad both comparisons on the edge 0--1 until neither can
survive a width-four cut. Other opposite comparisons are unchanged. -/
def longPaddedReflectionCycleRows : Fin 4 → List (Fin 15) :=
  ![[6, 7, 8, 0, 9, 10, 11, 1], [1, 12, 13, 14, 0, 2, 3], [3, 2, 4, 5], [5, 4, 7, 6]]

private abbrev paddedRows := longPaddedReflectionCycleRows

local instance (i : Fin 4) (x y : Fin 15) : Decidable (Before paddedRows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem longPaddedSharedSmall :
    ∀ (i j : Fin 4) (x : Fin 15), i ≠ j → x ∈ paddedRows i → x ∈ paddedRows j → x.val < 9 := by
  decide +kernel

local instance (i : Fin 4) (x y : Fin 9) :
    Decidable (Before (reflectionFourCycleRows true) i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem longPaddedStepProjects :
    ∀ (i : Fin 4) (x y : Fin 9),
      Before paddedRows i (x.castLE (by decide : 9 ≤ 15)) (y.castLE (by decide : 9 ≤ 15)) →
      Before (reflectionFourCycleRows true) i x y := by
  decide +kernel

theorem longPaddedReflectionCycleRows_halfFree (cutoff : ℕ) :
    HalfBridgeFree (Before longPaddedReflectionCycleRows) cutoff := by
  intro k hk b
  have small (j : Fin (k + 2)) : (b.vertex j).val < 9 := by
    obtain ⟨i, l, apart, first, second⟩ := bridgeCorner_twoPaths b j
    exact longPaddedSharedSmall i l (b.vertex j) apart first second
  let vertex (j : Fin (k + 2)) : Fin 9 := ⟨(b.vertex j).val, small j⟩
  let c : Bridge (Before (reflectionFourCycleRows true)) k :=
    { vertex := vertex
      arc := b.arc
      river := b.river
      distinctVertices := fun _ _ same => b.distinctVertices (Fin.ext (congrArg (fun v : Fin 9 => v.val) same))
      distinctArcs := b.distinctArcs
      river_ne_arc := b.river_ne_arc
      riverStep := longPaddedStepProjects _ _ _ b.riverStep
      arcStep := fun i => longPaddedStepProjects _ _ _ (b.arcStep i) }
  exact reflectionFourCycleRows_halfFree true cutoff hk c

private abbrev shortPathFirst : SimpleGraph (Fin 4) := (⊥ : SimpleGraph (Fin 4)) ⊔ edge 0 3
private abbrev shortPathSecond : SimpleGraph (Fin 4) := shortPathFirst ⊔ edge 3 2
private abbrev shortPath : SimpleGraph (Fin 4) := shortPathSecond ⊔ edge 2 1

private theorem shortPath_acyclic : shortPath.IsAcyclic := by
  have first : shortPathFirst.IsAcyclic := isAcyclic_bot.sup_edge_of_not_reachable
    (not_reachable_of_neighborSet_right_eq_empty (by decide) (by simp))
  have noTwo : shortPathFirst.neighborSet 2 = ∅ := by
    ext i
    fin_cases i <;> simp [shortPathFirst, SimpleGraph.edge]
  have second : shortPathSecond.IsAcyclic := first.sup_edge_of_not_reachable
    (not_reachable_of_neighborSet_right_eq_empty (by decide) noTwo)
  have noOne : shortPathSecond.neighborSet 1 = ∅ := by
    ext i
    fin_cases i <;> simp [shortPathSecond, shortPathFirst, SimpleGraph.edge]
  exact second.sup_edge_of_not_reachable (not_reachable_of_neighborSet_right_eq_empty (by decide) noOne)

local instance (i j : Fin 4) : Decidable ((halfSixShortOppositeGraph paddedRows 4).Adj i j) := by
  unfold halfSixShortOppositeGraph
  change Decidable (i ≠ j ∧ ∃ x y, Before paddedRows i x y ∧ Before paddedRows j y x ∧
    ((paddedRows i).idxOf y - (paddedRows i).idxOf x < 4 ∨ (paddedRows j).idxOf x - (paddedRows j).idxOf y < 4))
  infer_instance

set_option maxRecDepth 65536 in
private theorem shortPathEdges : ∀ i j : Fin 4,
    (halfSixShortOppositeGraph paddedRows 4).Adj i j ↔
      (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
      (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
  decide +kernel

theorem longPaddedReflectionCycleRows_shortGraph_acyclic :
    (halfSixShortOppositeGraph longPaddedReflectionCycleRows 4).IsAcyclic := by
  change (halfSixShortOppositeGraph paddedRows 4).IsAcyclic
  have shape : halfSixShortOppositeGraph paddedRows 4 = shortPath := by
    ext i j
    rw [shortPathEdges]
    fin_cases i <;> fin_cases j <;> simp [shortPath, shortPathSecond, shortPathFirst, SimpleGraph.edge]
  rw [shape]
  exact shortPath_acyclic

local instance (i j : Fin 4) : Decidable ((halfSixOppositeComparisonGraph paddedRows).Adj i j) := by
  unfold halfSixOppositeComparisonGraph HalfSixOppositeRows
  change Decidable (i ≠ j ∧ ∃ x y, Before paddedRows i x y ∧ Before paddedRows j y x)
  infer_instance

set_option maxRecDepth 65536 in
theorem longPaddedReflectionCycleRows_fullOppositeGraph :
    ∀ i j : Fin 4, (halfSixOppositeComparisonGraph longPaddedReflectionCycleRows).Adj i j ↔
      j = i + 1 ∨ i = j + 1 := by
  decide +kernel

private theorem longPaddedReflectionCycle_noOverlapTriangle :
    ∀ a b r : Fin 4, a ≠ b → r ≠ a → r ≠ b →
      (∃ x : Fin 15, x ∈ paddedRows r ∧ x ∈ paddedRows a) →
      (∃ y : Fin 15, y ∈ paddedRows a ∧ y ∈ paddedRows b) →
      ¬ (∃ z : Fin 15, z ∈ paddedRows b ∧ z ∈ paddedRows r) := by
  decide +kernel

private theorem longPaddedReflectionCycle_noCorner (i : Fin 4) (x y : Fin 15) :
    ¬ ThreeBridgeCornerPairOn paddedRows i x y := by
  rintro ⟨bridge, _⟩
  exact longPaddedReflectionCycle_noOverlapTriangle (bridge.arc 0) (bridge.arc 1) bridge.river
    (fun same => (by decide : (0 : Fin 2) ≠ 1) (bridge.distinctArcs same))
    (bridge.river_ne_arc 0) (bridge.river_ne_arc 1)
    ⟨bridge.vertex 0, bridge.riverStep.1, (bridge.arcStep 0).1⟩
    ⟨bridge.vertex 1, (bridge.arcStep 0).2.1, (bridge.arcStep 1).1⟩
    ⟨bridge.vertex 2, (bridge.arcStep 1).2.1, bridge.riverStep.2.1⟩

private def longPaddedCenter (i j : Fin 4) : ℕ :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 6 else 3

set_option maxRecDepth 65536 in
private theorem longPaddedCenter_shared :
    ∀ (i j : Fin 4), (halfSixShortOppositeGraph paddedRows 4).Adj i j → ∀ x : Fin 15,
      x ∈ paddedRows i → x ∈ paddedRows j →
      (paddedRows i).idxOf x + (paddedRows j).idxOf x = longPaddedCenter i j := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- The full opposite graph has a cycle. At width four, the short
graph criterion yields a capped witness with all 23 incidences. -/
theorem longPaddedReflectionCycleRows_full_mass_cleaning :
    ∃ v ≤ 15, ∃ q ≤ 18, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      (∑ i, (clean i).length) = 23 ∧ listOutputAverageCaps clean := by
  have zeroLong : halfSixSignedLongCornerDebit paddedRows 4 0 = 0 := by
    unfold halfSixSignedLongCornerDebit
    apply sum_eq_zero
    rintro ⟨i, x, y⟩ on
    exact (longPaddedReflectionCycle_noCorner i x y (mem_filter.mp on).2.1).elim
  have boundDegree : ∀ x : Fin 15, (occurrences (fun i => (paddedRows i).toFinset) x).card ≤ 2 := by
    unfold occurrences
    decide +kernel
  have m : (∑ i : Fin 4, (paddedRows i).length) = 23 := by decide +kernel
  have witness := regularization_list_output_average_half_six_of_short_opposite_forest
    (p := 18) (D := 2) (retention := 1) paddedRows (by decide +kernel)
    (longPaddedReflectionCycleRows_halfFree 6) (by decide) 0 0
    longPaddedReflectionCycleRows_shortGraph_acyclic longPaddedCenter
    (by decide +kernel)
    (fun i j active x a b => by
      rw [longPaddedCenter_shared i j active x a b]
      simp)
    (by decide +kernel) (by decide +kernel) boundDegree
    (by
      simp only [m, zeroLong, min_eq_right (Nat.zero_le 4), Nat.zero_mul, Nat.add_zero]
      norm_num)
  obtain ⟨v, vf, q, qf, clean, valid, free, lower, upper, caps⟩ := witness
  change 23 ≤ 1 * (∑ i, (clean i).length) at lower
  change (∑ i, (clean i).length) ≤ 23 at upper
  exact ⟨v, vf, q, qf, clean, valid, free, by omega, caps⟩

end OnlineReachabilityPreservers
