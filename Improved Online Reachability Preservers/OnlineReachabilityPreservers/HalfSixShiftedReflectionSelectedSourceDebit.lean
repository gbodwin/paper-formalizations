import OnlineReachabilityPreservers.HalfSixShiftedReflectionSelectedGraphDebit

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- Restrict the two-sided band charge to rows sourcing a selected
opposite comparison. Charge other comparisons by their margins. -/
noncomputable def halfSixSelectedSourceRepairDebit {n r : ℕ} (rows : Fin r → List (Fin n))
    (selected : SimpleGraph (Fin r)) (L T span : ℕ) : ℕ :=
  let covered (e : Fin r × Fin r × Fin n × Fin n) := selected.Adj e.1 e.2.1
  (∑ i, let clipped := min (min L span) (rows i).length
    clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
    halfSixSignedLongCornerDebit rows L span +
    min L (2 * T) * (∑ i, (halfSixRowsForBand rows covered i).length) +
    ∑ pair ∈ halfSixOppositeCasesOutside rows covered, halfSixOppositePairMarginalDebit rows L pair

theorem halfSixChosenBandRepairDebit_le_selected_source {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (positive : 0 < L)
    (selected : SimpleGraph (Fin r)) (T span : ℕ) :
    halfSixChosenBandRepairDebit rows origin sign T span (fun e => selected.Adj e.1 e.2.1) ≤
      halfSixSelectedSourceRepairDebit rows selected L T span := by
  unfold halfSixChosenBandRepairDebit halfSixSelectedSourceRepairDebit
  exact Nat.add_le_add_left
    (halfSixSignedOppositePairDebitOn_le_marginals rows origin sign positive (filter_subset _ _)) _

theorem halfSixSelectedSourceRepairDebit_le_whole_mass {n r : ℕ} (rows : Fin r → List (Fin n))
    (selected : SimpleGraph (Fin r)) (L T span : ℕ) :
    halfSixSelectedSourceRepairDebit rows selected L T span ≤
      halfSixSelectedGraphRepairDebit rows selected L T span := by
  unfold halfSixSelectedSourceRepairDebit halfSixSelectedGraphRepairDebit
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact sum_le_sum fun i _ => halfSixRowsForBand_length_le rows _ i

/-- Cut origins need to certify the chosen opposite comparisons.
The smaller, origin-independent budget then suffices for cleaning. -/
theorem regularization_list_output_average_half_six_of_selected_source_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (selected : SimpleGraph (Fin r)) (T span : ℕ) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (fit : ∀ pair ∈ halfSixSignedOppositeCases rows, selected.Adj pair.1 pair.2.1 →
      halfSixOppositeCaseFitsBand rows origin sign T pair)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixSelectedSourceRepairDebit rows selected L T span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_chosen_band_debit rows simple half positive
    origin sign T span (fun e => selected.Adj e.1 e.2.1) fit rowSupport mass degree
  have raw := halfSixChosenBandRepairDebit_le_selected_source rows origin sign positive selected T span
  have smaller : (halfSixChosenBandRepairDebit rows origin sign T span
      (fun e => selected.Adj e.1 e.2.1) : ℚ) / L ≤
      (halfSixSelectedSourceRepairDebit rows selected L T span : ℚ) / L :=
    div_le_div_of_nonneg_right (by exact_mod_cast raw) (Nat.cast_nonneg L)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add smaller le_rfl)
    (Nat.cast_nonneg retention)) _).trans debit

/-- Compatible reflected centers certify the selected-source budget
before choosing the origins. The selected graph can be cyclic. -/
theorem regularization_list_output_average_half_six_of_selected_source_reflection
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (selected : SimpleGraph (Fin r)) (T span : ℕ) (sign : Fin r → Bool) (center : Fin r → Fin r → ℕ)
    (different : ∀ i j, selected.Adj i j → sign i ≠ sign j)
    (near : ∀ i j, selected.Adj i j → ∀ x, x ∈ rows i → x ∈ rows j →
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T)
    (closed : ∀ i (walk : selected.Walk i i),
      walk.phaseWeight (fun u v => phaseSignedValue (sign v) (-((center u v : ZMod L) + 1))) = 0)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixSelectedSourceRepairDebit rows selected L T span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨origin, rules⟩ := exists_phaseOrigins_of_closed_walks selected positive sign
    (fun i j => -((center i j : ZMod L) + 1)) different closed
  apply regularization_list_output_average_half_six_of_selected_source_debit rows simple half positive
    selected T span origin sign _ rowSupport mass degree debit
  exact halfSixOppositeCaseFitsBand_of_reflected_centers rows origin sign positive selected T center
    different near rules

private def sourceDebitRows : Fin 4 → List (Fin 6) :=
  ![[0, 1], [1, 0], [2, 3, 4, 5], [3, 2]]

private def sourceDebitGraph : SimpleGraph (Fin 4) := SimpleGraph.edge 0 1

private def sourceDebitSign (i : Fin 4) : Bool := decide (i = 0 ∨ i = 2)

private abbrev OppositeCase := Fin 4 × Fin 4 × Fin 6 × Fin 6

private def sourceDebitCases : Finset OppositeCase :=
  {(0, 1, 0, 1), (1, 0, 1, 0), (2, 3, 2, 3), (3, 2, 3, 2)}

local instance (i : Fin 4) (x y : Fin 6) : Decidable (Before sourceDebitRows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem sourceDebit_adj_iff (i j : Fin 4) :
    sourceDebitGraph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  simp [sourceDebitGraph, SimpleGraph.edge]
  grind

set_option maxRecDepth 65536 in
private theorem sourceDebit_prefix_checked :
    ∀ (fuel river last : Fin 4) (x z y : Fin 6), last < river →
      Before sourceDebitRows river x y → Before sourceDebitRows last z y →
      SourceAudit.rainbowSearch sourceDebitRows fuel.val
        ((List.finRange 4).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

private theorem sourceDebit_half_free (cutoff : ℕ) :
    HalfBridgeFree (Before sourceDebitRows) cutoff :=
  SourceAudit.halfFree_of_no_earlier_last_rainbow_prefix sourceDebitRows sourceDebit_prefix_checked cutoff

private theorem sourceDebit_no_overlap_triangle :
    ∀ a b r : Fin 4, a ≠ b → r ≠ a → r ≠ b →
      (∃ x : Fin 6, x ∈ sourceDebitRows r ∧ x ∈ sourceDebitRows a) →
      (∃ y : Fin 6, y ∈ sourceDebitRows a ∧ y ∈ sourceDebitRows b) →
      ¬ (∃ z : Fin 6, z ∈ sourceDebitRows b ∧ z ∈ sourceDebitRows r) := by
  decide +kernel

private theorem sourceDebit_zero_corners : halfSixSignedLongCornerDebit sourceDebitRows 4 0 = 0 := by
  unfold halfSixSignedLongCornerDebit
  apply sum_eq_zero
  rintro ⟨i, x, y⟩ selected
  obtain ⟨bridge, _⟩ := (mem_filter.mp selected).2.1
  exact (sourceDebit_no_overlap_triangle (bridge.arc 0) (bridge.arc 1) bridge.river
    (fun same => (by decide : (0 : Fin 2) ≠ 1) (bridge.distinctArcs same))
    (bridge.river_ne_arc 0) (bridge.river_ne_arc 1)
    ⟨bridge.vertex 0, bridge.riverStep.1, (bridge.arcStep 0).1⟩
    ⟨bridge.vertex 1, (bridge.arcStep 0).2.1, (bridge.arcStep 1).1⟩
    ⟨bridge.vertex 2, (bridge.arcStep 1).2.1, bridge.riverStep.2.1⟩).elim

private theorem sourceDebit_exactCases :
    halfSixSignedOppositeCases sourceDebitRows = sourceDebitCases := by
  have checked : ∀ i j x y, (i ≠ j ∧ Before sourceDebitRows i x y ∧ Before sourceDebitRows j y x) ↔
      (i, j, x, y) ∈ sourceDebitCases := by decide +kernel
  ext p
  rcases p with ⟨i, j, x, y⟩
  simpa only [halfSixSignedOppositeCases, mem_filter, mem_univ, true_and] using checked i j x y

private theorem sourceDebit_cover_sources :
    halfSixSourceRowsForBand sourceDebitRows (fun e => sourceDebitGraph.Adj e.1 e.2.1) = {0, 1} := by
  unfold halfSixSourceRowsForBand
  rw [sourceDebit_exactCases]
  have kept : sourceDebitCases.filter (fun e => sourceDebitGraph.Adj e.1 e.2.1) =
      ({(0, 1, 0, 1), (1, 0, 1, 0)} : Finset OppositeCase) := by
    ext e
    simp [sourceDebitCases, sourceDebit_adj_iff]
    grind
  rw [kept]
  simp

private theorem sourceDebit_uncovered :
    halfSixOppositeCasesOutside sourceDebitRows (fun e => sourceDebitGraph.Adj e.1 e.2.1) =
      {(2, 3, 2, 3), (3, 2, 3, 2)} := by
  unfold halfSixOppositeCasesOutside
  rw [sourceDebit_exactCases]
  ext e
  simp [sourceDebitCases, sourceDebit_adj_iff]
  grind

private theorem sourceDebit_source_charge :
    halfSixSelectedSourceRepairDebit sourceDebitRows sourceDebitGraph 4 1 0 = 10 := by
  unfold halfSixSelectedSourceRepairDebit
  dsimp only
  rw [sourceDebit_zero_corners, sourceDebit_uncovered]
  have sourceMass : (∑ i, (halfSixRowsForBand sourceDebitRows
      (fun e => sourceDebitGraph.Adj e.1 e.2.1) i).length) = 4 := by
    unfold halfSixRowsForBand
    rw [sourceDebit_cover_sources]
    decide +kernel
  rw [sourceMass]
  norm_num [Fin.sum_univ_four, halfSixOppositePairMarginalDebit, sourceDebitRows]

private theorem sourceDebit_old_charge :
    halfSixSelectedGraphRepairDebit sourceDebitRows sourceDebitGraph 4 1 0 = 22 := by
  unfold halfSixSelectedGraphRepairDebit
  rw [sourceDebit_zero_corners]
  change _ + _ + _ + (∑ pair ∈ halfSixOppositeCasesOutside sourceDebitRows
    (fun e => sourceDebitGraph.Adj e.1 e.2.1), halfSixOppositePairMarginalDebit sourceDebitRows 4 pair) = 22
  rw [sourceDebit_uncovered]
  norm_num [Fin.sum_univ_four, halfSixOppositePairMarginalDebit, sourceDebitRows]

/-- A sparse selected graph can certify a smaller budget than
charging the whole input for its boundary band. -/
theorem halfSixSelectedSourceRepairDebit_strict :
    ∃ (rows : Fin 4 → List (Fin 6)) (selected : SimpleGraph (Fin 4)),
      HalfBridgeFree (Before rows) 6 ∧
      halfSixSelectedSourceRepairDebit rows selected 4 1 0 = 10 ∧
      halfSixSelectedGraphRepairDebit rows selected 4 1 0 = 22 :=
  ⟨sourceDebitRows, sourceDebitGraph, sourceDebit_half_free 6,
    sourceDebit_source_charge, sourceDebit_old_charge⟩

/-- At width four the selected-source bound gives a factor-two
capped cleaner for the strict example. -/
theorem halfSixSelectedSourceRepairDebit_example_cleaning :
    ∃ v ≤ 6, ∃ q ≤ 12, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      5 ≤ (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ 10 ∧ listOutputAverageCaps clean := by
  let origin : Fin 4 → Fin 4 := fun i => if i = 0 then 2 else 0
  have size : (∑ i : Fin 4, (sourceDebitRows i).length) = 10 := by decide +kernel
  have deg : ∀ x : Fin 6, (occurrences (fun i => (sourceDebitRows i).toFinset) x).card ≤ 2 := by
    unfold occurrences
    decide +kernel
  have originFits : ∀ i j x y, (i, j, x, y) ∈ sourceDebitCases →
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      halfSixOppositeCaseFitsBand sourceDebitRows origin sourceDebitSign 1 (i,j,x,y) := by
    unfold halfSixOppositeCaseFitsBand
    decide +kernel
  obtain ⟨v, vf, q, qf, clean, valid, free, low, high, caps⟩ :=
    regularization_list_output_average_half_six_of_selected_source_debit
      (p := 12) (D := 2) (retention := 2) sourceDebitRows (by decide +kernel)
      (sourceDebit_half_free 6) (by decide) sourceDebitGraph 1 0 origin sourceDebitSign
      (by
        rintro ⟨i,j,x,y⟩ hit edge
        rw [sourceDebit_exactCases] at hit
        exact originFits i j x y hit ((sourceDebit_adj_iff i j).mp edge))
      (by decide +kernel) (by decide +kernel) deg
      (by rw [size, sourceDebit_source_charge]; norm_num)
  rw [size] at low high
  exact ⟨v, vf, q, qf, clean, valid, free, by omega, high, caps⟩

end OnlineReachabilityPreservers
