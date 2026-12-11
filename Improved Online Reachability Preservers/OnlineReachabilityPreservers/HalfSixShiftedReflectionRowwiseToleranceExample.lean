import OnlineReachabilityPreservers.HalfSixShiftedReflectionOptimalRowwiseBandDebit

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- Two disjoint pairs of opposite rows. -/
def rowwiseToleranceExampleRows : Fin 4 → List (Fin 12) :=
  ![[0, 1, 2, 3, 4, 5], [5, 4, 3, 2, 1, 0], [6, 7, 8, 9, 10, 11], [11, 10, 9, 8, 7, 6]]

def rowwiseToleranceExampleOrigins : Fin 4 → Fin 7 := ![2, 0, 3, 0]

def rowwiseToleranceExampleSigns : Fin 4 → Bool := ![true, false, true, false]

private abbrev rows := rowwiseToleranceExampleRows
private abbrev origins := rowwiseToleranceExampleOrigins
private abbrev signs := rowwiseToleranceExampleSigns

local instance (i : Fin 4) (x y : Fin 12) : Decidable (Before rows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem label_group :
    ∀ (i : Fin 4) (x : Fin 12), x ∈ rows i → (i.val < 2 ↔ x.val < 6) := by
  decide +kernel

private theorem no_parallel : ∀ (i j : Fin 4) (x y : Fin 12), i ≠ j →
    Before rows i x y → ¬ Before rows j x y := by
  decide +kernel

theorem rowwiseToleranceExampleRows_full_free (cutoff : ℕ) :
    BridgeFree (Before rowwiseToleranceExampleRows) cutoff := by
  intro k _
  refine ⟨fun b => ?_⟩
  cases k with
  | zero =>
    exact no_parallel b.river (b.arc 0) (b.vertex 0) (b.vertex 1) (b.river_ne_arc 0)
      b.riverStep (b.arcStep 0)
  | succ k =>
    let j : Fin (k + 2) := ⟨1, by omega⟩
    let a := b.arc 0
    let c := b.arc j
    let r := b.river
    have join : (0 : Fin (k + 2)).succ = j.castSucc := Fin.ext rfl
    have adjacent : a.val < 2 ↔ c.val < 2 := by
      have first := label_group a (b.vertex (0 : Fin (k + 2)).succ) (b.arcStep 0).2.1
      have second := label_group c (b.vertex j.castSucc) (b.arcStep j).1
      rw [join] at first
      exact first.trans second.symm
    have firstRiver : r.val < 2 ↔ a.val < 2 :=
      (label_group r (b.vertex 0) b.riverStep.1).trans (label_group a (b.vertex 0) (b.arcStep 0).1).symm
    have apart : a.val ≠ c.val := fun eq => (by
      intro same
      have value := congrArg Fin.val (b.distinctArcs same)
      change 0 = 1 at value
      omega : a ≠ c) (Fin.ext eq)
    have rA : r.val ≠ a.val := fun eq => b.river_ne_arc 0 (Fin.ext eq)
    have rC : r.val ≠ c.val := fun eq => b.river_ne_arc j (Fin.ext eq)
    omega

private abbrev OppositeCase := Fin 4 × Fin 4 × Fin 12 × Fin 12

private def isCase : OppositeCase → Prop
  | ⟨i, j, x, y⟩ =>
    (i = 0 ∧ j = 1 ∧ y.val < 6 ∧ x < y) ∨
    (i = 1 ∧ j = 0 ∧ x.val < 6 ∧ y < x) ∨
    (i = 2 ∧ j = 3 ∧ 6 ≤ x.val ∧ x < y) ∨
    (i = 3 ∧ j = 2 ∧ 6 ≤ y.val ∧ y < x)

local instance (a : OppositeCase) : Decidable (isCase a) := by
  rcases a with ⟨i,j,x,y⟩
  unfold isCase
  infer_instance

private def caseSet : Finset OppositeCase := univ.filter isCase

set_option maxRecDepth 65536 in
private theorem exact_caseSet : halfSixSignedOppositeCases rows = caseSet := by
  have same : ∀ (i j : Fin 4) (x y : Fin 12),
      i ≠ j ∧ Before rows i x y ∧ Before rows j y x ↔ isCase (i, j, x, y) := by
    decide +kernel
  ext a
  rcases a with ⟨i,j,x,y⟩
  simpa only [halfSixSignedOppositeCases, caseSet, mem_filter, mem_univ, true_and] using same i j x y

private def requiredTolerance (i : Fin 4) : ℕ := if i.val < 2 then 1 else 2

set_option maxRecDepth 65536 in
private theorem reflected_ranks_table :
    ∀ (i j : Fin 4) (x y : Fin 12), isCase (i, j, x, y) →
      signs i ≠ signs j ∧
      (rows i).idxOf x + (origins i).val + ((rows j).idxOf x + (origins j).val) =
        (if i.val < 2 then 7 else 8) ∧
      (rows i).idxOf y + (origins i).val + ((rows j).idxOf y + (origins j).val) =
        (if i.val < 2 then 7 else 8) := by
  decide +kernel

private theorem fit_at_tolerance (i j : Fin 4) (x y : Fin 12) (t : ℕ)
    (present : (i, j, x, y) ∈ caseSet) :
    halfSixOppositeCaseFitsRowwiseBand rows origins signs (fun _ => t) (i, j, x, y) ↔
      requiredTolerance i ≤ t := by
  obtain ⟨different, start, finish⟩ := reflected_ranks_table i j x y (mem_filter.mp present).2
  let leftRank := (rows i).idxOf x + (origins i).val + ((rows j).idxOf x + (origins j).val)
  let rightRank := (rows i).idxOf y + (origins i).val + ((rows j).idxOf y + (origins j).val)
  change (signs i ≠ signs j ∧ 0 < (leftRank + t + 1) / 7 ∧
      rightRank ≤ 7 * ((leftRank + t + 1) / 7) - 1 + t) ∨ 7 ≤ 2 * t ↔ requiredTolerance i ≤ t
  change leftRank = _ at start
  change rightRank = _ at finish
  rw [start, finish, and_iff_right different]
  by_cases first : i.val < 2
  · simp only [first, ite_true, requiredTolerance]
    omega
  · simp only [first, ite_false, requiredTolerance]
    omega

private noncomputable def caseCharge (a : OppositeCase) : ℕ :=
  halfSixSignedOppositePairDebitOn rows origins signs {a}

private def sourceCaseSet (i : Fin 4) : Finset OppositeCase :=
  caseSet.filter (fun a => a.1 = i)

private theorem phaseCharge_table :
    ∀ i : Fin 4, (∑ a ∈ sourceCaseSet i, caseCharge a) = if i.val < 2 then 15 else 25 := by
  unfold caseCharge halfSixSignedOppositePairDebitOn
  simp only [sum_singleton]
  decide +kernel

private theorem sourceDebit_formula (i : Fin 4) (t : Fin 5) :
    halfSixSourceDebitAtTolerance rows origins signs i t.val =
      if requiredTolerance i ≤ t.val then min (min 7 (2 * t.val) * 6) (if i.val < 2 then 15 else 25)
      else (if i.val < 2 then 15 else 25) := by
  unfold halfSixSourceDebitAtTolerance
  dsimp only
  rw [exact_caseSet]
  have pos : (caseSet.filter (fun a => a.1 = i ∧
      halfSixOppositeCaseFitsRowwiseBand rows origins signs (fun _ => t.val) a)) =
      if requiredTolerance i ≤ t.val then sourceCaseSet i else ∅ := by
    ext a
    rcases a with ⟨u,v,x,y⟩
    by_cases enough : requiredTolerance i ≤ t.val
    · simp only [enough, ite_true, mem_filter, sourceCaseSet, and_congr_right_iff]
      intro on
      rw [fit_at_tolerance u v x y t.val on]
      constructor
      · exact And.left
      · rintro same
        exact ⟨same, same ▸ enough⟩
    · simp only [enough, ite_false, mem_filter, notMem_empty, iff_false]
      rintro ⟨on, same, fits⟩
      exact enough (same ▸ (fit_at_tolerance u v x y t.val on).mp fits)
  have neg : (caseSet.filter (fun a => a.1 = i ∧
      ¬halfSixOppositeCaseFitsRowwiseBand rows origins signs (fun _ => t.val) a)) =
      if requiredTolerance i ≤ t.val then ∅ else sourceCaseSet i := by
    ext a
    rcases a with ⟨u,v,x,y⟩
    by_cases enough : requiredTolerance i ≤ t.val
    · simp only [enough, ite_true, mem_filter, notMem_empty, iff_false]
      rintro ⟨on, same, unfit⟩
      exact unfit ((fit_at_tolerance u v x y t.val on).mpr (same ▸ enough))
    · simp only [enough, ite_false, mem_filter, sourceCaseSet, and_congr_right_iff]
      intro on
      rw [fit_at_tolerance u v x y t.val on]
      constructor
      · exact And.left
      · intro same
        exact ⟨same, fun fit => enough (same ▸ fit)⟩
  have length : (rows i).length = 6 := by fin_cases i <;> rfl
  rw [pos, neg, length]
  by_cases enough : requiredTolerance i ≤ t.val
  · simp only [enough, ite_true, sum_empty, Nat.add_zero]
    exact congrArg (min _) (phaseCharge_table i)
  · simp only [enough, ite_false, sum_empty, Nat.min_zero, Nat.zero_add]
    exact phaseCharge_table i

private theorem sourceDebit_saturated (i : Fin 4) (T : ℕ) (sat : 7 ≤ 2 * T) :
    halfSixSourceDebitAtTolerance rows origins signs i T =
      halfSixSourceDebitAtTolerance rows origins signs i 4 := by
  unfold halfSixSourceDebitAtTolerance
  dsimp only
  have yes (width : ℕ) (wide : 7 ≤ 2 * width) (a : OppositeCase) :
      halfSixOppositeCaseFitsRowwiseBand rows origins signs (fun _ => width) a := Or.inr wide
  simp only [yes T sat, yes 4 (by decide), not_true, and_false, filter_false, sum_empty,
    Nat.add_zero, min_eq_left sat, min_eq_left (show 7 ≤ 2 * 4 by decide)]

private theorem zero_corner_charge : halfSixSignedLongCornerDebit rows 7 0 = 0 := by
  unfold halfSixSignedLongCornerDebit
  apply sum_eq_zero
  rintro ⟨i, x, y⟩ present
  obtain ⟨witness, _⟩ := (mem_filter.mp present).2.1
  exact ((rowwiseToleranceExampleRows_full_free 3 (k := 1) (by decide)).false witness).elim

private theorem best_source_value (i : Fin 4) :
    ∃ T ≤ 4, halfSixSourceDebitAtTolerance rows origins signs i T = if i.val < 2 then 12 else 24 := by
  have first := sourceDebit_formula i 1
  have second := sourceDebit_formula i 2
  by_cases small : i.val < 2
  · exact ⟨1, by decide, by simpa [requiredTolerance, small] using first⟩
  · exact ⟨2, by decide, by simpa [requiredTolerance, small] using second⟩

private theorem source_value_lower (i : Fin 4) (T : Fin 5) :
    (if i.val < 2 then 12 else 24) ≤ halfSixSourceDebitAtTolerance rows origins signs i T.val := by
  rw [sourceDebit_formula i T]
  fin_cases i <;> fin_cases T <;> decide

private theorem exact_source_minimum (i : Fin 4) :
    let costs := (range (halfSixFirstSaturatedTolerance 7 + 1)).image (halfSixSourceDebitAtTolerance rows origins signs i)
    ∀ nonempty : costs.Nonempty, costs.min' nonempty = if i.val < 2 then 12 else 24 := by
  dsimp only
  intro present
  apply le_antisymm
  · obtain ⟨T, small, cost⟩ := best_source_value i
    apply min'_le
    exact mem_image.mpr ⟨T, mem_range.mpr (Nat.lt_succ_of_le small), cost⟩
  · apply le_min'
    intro cost on
    obtain ⟨T, small, rfl⟩ := mem_image.mp on
    exact source_value_lower i ⟨T, mem_range.mp small⟩

/-- Separate tolerances have exact minimum debit 72 at the specified
origins and signs. -/
theorem rowwiseToleranceExample_optimum :
    halfSixMinimumRowwiseBandRepairDebit rowwiseToleranceExampleRows rowwiseToleranceExampleOrigins
      rowwiseToleranceExampleSigns 0 = 72 := by
  unfold halfSixMinimumRowwiseBandRepairDebit
  rw [zero_corner_charge]
  simp only [min_eq_right (Nat.zero_le 7), Nat.add_zero]
  simp_rw [exact_source_minimum]
  decide +kernel

private theorem uniform_cost_at_small_tolerance (T : Fin 5) :
    74 ≤ ∑ i : Fin 4, halfSixSourceDebitAtTolerance rows origins signs i T.val := by
  simp_rw [sourceDebit_formula _ T]
  fin_cases T <;> decide +kernel

/-- At the same origins and signs, every shared tolerance has debit
at least 74 even when saturation is available. Tolerance one attains it. -/
theorem rowwiseToleranceExample_uniform_optimum :
    (∀ T : ℕ, 74 ≤ ∑ i : Fin 4, halfSixSourceDebitAtTolerance rowwiseToleranceExampleRows
      rowwiseToleranceExampleOrigins rowwiseToleranceExampleSigns i T) ∧
      (∑ i : Fin 4, halfSixSourceDebitAtTolerance rowwiseToleranceExampleRows
        rowwiseToleranceExampleOrigins rowwiseToleranceExampleSigns i 1) = 74 := by
  change (∀ T : ℕ, 74 ≤ ∑ i : Fin 4, halfSixSourceDebitAtTolerance rows origins signs i T) ∧
    (∑ i : Fin 4, halfSixSourceDebitAtTolerance rows origins signs i 1) = 74
  constructor
  · intro T
    by_cases small : T < 5
    · exact uniform_cost_at_small_tolerance ⟨T, small⟩
    · simp_rw [sourceDebit_saturated _ _ (by omega : 7 ≤ 2 * T)]
      exact uniform_cost_at_small_tolerance 4
  · change (∑ i : Fin 4, halfSixSourceDebitAtTolerance rows origins signs i (1 : Fin 5).val) = 74
    simp_rw [sourceDebit_formula _ 1]
    decide +kernel

/-- At retention factor fourteen, the rowwise debit meets the
numerical allowance and every shared tolerance exceeds it. -/
theorem rowwiseToleranceExample_strict_budget :
    (24 : ℚ) + 14 * ((halfSixMinimumRowwiseBandRepairDebit rowwiseToleranceExampleRows
      rowwiseToleranceExampleOrigins rowwiseToleranceExampleSigns 0 : ℚ) / 7 + 12) ≤ 14 * 24 ∧
      ∀ T : ℕ, (14 : ℚ) * 24 < 24 + 14 * ((↑(∑ i : Fin 4,
        halfSixSourceDebitAtTolerance rowwiseToleranceExampleRows rowwiseToleranceExampleOrigins
          rowwiseToleranceExampleSigns i T) : ℚ) / 7 + 12) := by
  constructor
  · rw [rowwiseToleranceExample_optimum]
    norm_num
  · intro T
    have lower := rowwiseToleranceExample_uniform_optimum.1 T
    have castLower : (74 : ℚ) ≤ ↑(∑ i : Fin 4, halfSixSourceDebitAtTolerance
        rowwiseToleranceExampleRows rowwiseToleranceExampleOrigins rowwiseToleranceExampleSigns i T) := by
      exact_mod_cast lower
    linarith

/-- The separate tolerances meet the sparse repair budget at retention
factor fourteen. -/
theorem rowwiseToleranceExample_capped_cleaning :
    ∃ v ≤ 12, ∃ q ≤ 12, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      2 ≤ (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ 24 ∧ listOutputAverageCaps clean := by
  have mass : (∑ i : Fin 4, (rows i).length) = 24 := by decide +kernel
  have deg : ∀ x : Fin 12, (occurrences (fun i => (rows i).toFinset) x).card ≤ 2 := by
    unfold occurrences
    decide +kernel
  obtain ⟨v, vf, q, qf, clean, valid, free, low, high, caps⟩ :=
    regularization_list_output_average_half_six_of_minimum_rowwise_band_debit
      (p := 12) (D := 2) (retention := 14) rows (by decide +kernel)
      (rowwiseToleranceExampleRows_full_free 6).halfFree (by decide)
      origins signs 0 (by decide +kernel) (by decide +kernel) deg
      (by rw [mass, rowwiseToleranceExample_optimum]; norm_num)
  rw [mass] at low high
  exact ⟨v, vf, q, qf, clean, valid, free, by omega, high, caps⟩

end OnlineReachabilityPreservers
