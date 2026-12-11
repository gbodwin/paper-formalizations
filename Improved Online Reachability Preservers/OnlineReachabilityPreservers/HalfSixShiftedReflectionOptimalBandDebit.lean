import OnlineReachabilityPreservers.HalfSixShiftedReflectionExceptionDebit

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

/-- Pay once for each source of a chosen case. Pay individually
for every case left out of the choice. -/
noncomputable def sourceCaseDebit {α ι : Type*} [DecidableEq ι] (cases : Finset α)
    (source : α → ι) (price : ι → ℕ) (weight : α → ℕ) (chosen : α → Prop) : ℕ :=
  (∑ i ∈ (cases.filter chosen).image source, price i) +
    ∑ a ∈ cases.filter (fun a => ¬ chosen a), weight a

private theorem sourceCaseDebit_eq_sum {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (cases : Finset α) (source : α → ι) (price : ι → ℕ) (weight : α → ℕ) (chosen : α → Prop) :
    sourceCaseDebit cases source price weight chosen =
      ∑ i, ((if i ∈ (cases.filter chosen).image source then price i else 0) +
        (∑ a ∈ cases.filter (fun a => source a = i ∧ ¬chosen a), weight a)) := by
  unfold sourceCaseDebit
  rw [sum_add_distrib]
  congr 1
  · rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_image, mem_filter, mem_univ, true_and]
  · rw [← sum_fiberwise_of_maps_to (g := source) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro i _
    congr 1
    ext a
    simp only [mem_filter]
    tauto

private theorem sourceCaseDebit_split {α ι : Type*} [DecidableEq ι]
    (cases : Finset α) (source : α → ι) (weight : α → ℕ) (eligible : α → Prop) (i : ι) :
    (∑ a ∈ cases.filter (fun a => source a = i ∧ eligible a), weight a) +
    (∑ a ∈ cases.filter (fun a => source a = i ∧ ¬eligible a), weight a) =
      ∑ a ∈ cases.filter (fun a => source a = i), weight a := by
  simpa only [filter_filter] using
    sum_filter_add_sum_filter_not (cases.filter (fun a => source a = i)) eligible weight

/-- With a fixed band cost on each source row, an optimal choice
uses that band's full eligible set exactly when it costs less
than treating those cases individually. -/
theorem exists_optimal_sourceCaseDebit {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (cases : Finset α) (source : α → ι) (price : ι → ℕ) (weight : α → ℕ)
    (eligible : α → Prop) :
    let eligibleCost (i : ι) := ∑ a ∈ cases.filter (fun a => source a = i ∧ eligible a), weight a
    let mandatory (i : ι) := ∑ a ∈ cases.filter (fun a => source a = i ∧ ¬eligible a), weight a
    ∃ chosen : α → Prop, (∀ a, chosen a → eligible a) ∧
      sourceCaseDebit cases source price weight chosen = (∑ i, (min (price i) (eligibleCost i) + mandatory i)) ∧
      ∀ other : α → Prop, (∀ a ∈ cases, other a → eligible a) →
        sourceCaseDebit cases source price weight chosen ≤ sourceCaseDebit cases source price weight other := by
  dsimp only
  let eligibleCost (i : ι) := ∑ a ∈ cases.filter (fun a => source a = i ∧ eligible a), weight a
  let mandatory (i : ι) := ∑ a ∈ cases.filter (fun a => source a = i ∧ ¬eligible a), weight a
  let chosen (a : α) := eligible a ∧ price (source a) < eligibleCost (source a)
  have sourceChosen (i : ι) : i ∈ (cases.filter chosen).image source ↔ price i < eligibleCost i := by
    constructor
    · intro hit
      obtain ⟨a, accepted, rfl⟩ := mem_image.mp hit
      exact (mem_filter.mp accepted).2.2
    · intro cheap
      have existsCase : (cases.filter (fun a => source a = i ∧ eligible a)).Nonempty := by
        by_contra none
        have eq := not_nonempty_iff_eq_empty.mp none
        have zero : eligibleCost i = 0 := by simp only [eligibleCost, eq, sum_empty]
        omega
      obtain ⟨a, present⟩ := existsCase
      obtain ⟨included, same, fit⟩ := mem_filter.mp present
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨included, fit, same ▸ cheap⟩, same⟩
  have optimalValue : sourceCaseDebit cases source price weight chosen =
      ∑ i, (min (price i) (eligibleCost i) + mandatory i) := by
    rw [sourceCaseDebit_eq_sum]
    apply sum_congr rfl
    intro i _
    by_cases cheap : price i < eligibleCost i
    · rw [min_eq_left cheap.le]
      split
      · apply congrArg (price i + ·)
        apply sum_congr _ (fun _ _ => rfl)
        ext a
        simp only [mem_filter, chosen]
        by_cases same : source a = i <;> simp [same, cheap]
      · rename_i unpaid
        apply (unpaid ?_).elim
        simpa only [mem_image, mem_filter] using (sourceChosen i).mpr cheap
    · rw [min_eq_right (Nat.le_of_not_gt cheap)]
      split
      · rename_i paid
        apply (cheap ((sourceChosen i).mp ?_)).elim
        simpa only [mem_image, mem_filter] using paid
      · rw [zero_add]
        change _ = (∑ a ∈ cases.filter (fun a => source a = i ∧ eligible a), weight a) +
          ∑ a ∈ cases.filter (fun a => source a = i ∧ ¬eligible a), weight a
        rw [sourceCaseDebit_split]
        apply sum_congr _ (fun _ _ => rfl)
        ext a
        simp only [mem_filter, chosen]
        by_cases same : source a = i <;> simp [same, cheap]
  refine ⟨chosen, (fun _ accepted => accepted.1), optimalValue, ?_⟩
  intro other admissible
  rw [optimalValue, sourceCaseDebit_eq_sum]
  apply sum_le_sum
  intro i _
  by_cases paid : i ∈ (cases.filter other).image source
  · have mandatoryBelow : mandatory i ≤
        ∑ a ∈ cases.filter (fun a => source a = i ∧ ¬other a), weight a := by
      apply sum_le_sum_of_subset
      intro a hit
      obtain ⟨included, same, notFit⟩ := mem_filter.mp hit
      exact mem_filter.mpr ⟨included, same, fun selected => notFit (admissible a included selected)⟩
    rw [ite_eq_left paid]
    exact Nat.add_le_add (min_le_left _ _) mandatoryBelow
  · have outside : cases.filter (fun a => source a = i ∧ ¬other a) =
        cases.filter (fun a => source a = i) := by
      ext a
      simp only [mem_filter, and_congr_right_iff]
      intro included
      constructor
      · exact And.left
      · intro same
        exact ⟨same, fun selected => paid (mem_image.mpr ⟨a, mem_filter.mpr ⟨included, selected⟩, same⟩)⟩
    rw [ite_eq_right paid, zero_add, outside, ← sourceCaseDebit_split cases source weight eligible i]
    exact Nat.add_le_add_right (min_le_right _ _) _

private abbrev OppositeCase (n r : ℕ) := Fin r × Fin r × Fin n × Fin n

private noncomputable def oppositeCasePhaseCharge {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (pair : OppositeCase n r) : ℕ :=
  halfSixSignedOppositePairDebitOn rows origin sign {pair}

private theorem halfSixChosenBandRepairDebit_eq_sourceCaseDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (T span : ℕ) (chosen : OppositeCase n r → Prop) :
    halfSixChosenBandRepairDebit rows origin sign T span chosen =
      (∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
      halfSixSignedLongCornerDebit rows L span +
      sourceCaseDebit (halfSixSignedOppositeCases rows) Prod.fst
        (fun i => min L (2 * T) * (rows i).length) (oppositeCasePhaseCharge rows origin sign) chosen := by
  unfold halfSixChosenBandRepairDebit sourceCaseDebit
  rw [← Nat.add_assoc]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  let active := (filter chosen (halfSixSignedOppositeCases rows)).image Prod.fst
  change (∑ i, min L (2 * T) * (if i ∈ active then rows i else []).length) =
    ∑ i ∈ active, min L (2 * T) * (rows i).length
  calc
    _ = ∑ i, if i ∈ active then min L (2 * T) * (rows i).length else 0 := by
      apply sum_congr rfl
      intro i _
      split <;> simp_all
    _ = _ := by rw [← sum_filter, filter_univ_mem]

/-- For fixed origins and signs, use the less expensive of the band
and the individual eligible comparisons on each source row. Always
charge the other comparisons individually. This is a debit for the
repair, with corner and band overlaps still counted separately. -/
noncomputable def halfSixOptimalBandRepairDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ) : ℕ :=
  let cases := halfSixSignedOppositeCases rows
  let fit := halfSixOppositeCaseFitsBand rows origin sign T
  let weight := oppositeCasePhaseCharge rows origin sign
  (∑ i, let clipped := min (min L span) (rows i).length
    clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
    halfSixSignedLongCornerDebit rows L span +
    ∑ i, (min (min L (2 * T) * (rows i).length)
      (∑ a ∈ cases.filter (fun a => a.1 = i ∧ fit a), weight a) +
      (∑ a ∈ cases.filter (fun a => a.1 = i ∧ ¬fit a), weight a))

theorem exists_optimal_halfSixChosenBandRepairDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ) :
    ∃ chosen : Fin r × Fin r × Fin n × Fin n → Prop,
      (∀ pair, chosen pair → halfSixOppositeCaseFitsBand rows origin sign T pair) ∧
      halfSixChosenBandRepairDebit rows origin sign T span chosen =
        halfSixOptimalBandRepairDebit rows origin sign T span ∧
      ∀ other : Fin r × Fin r × Fin n × Fin n → Prop,
        (∀ pair ∈ halfSixSignedOppositeCases rows, other pair → halfSixOppositeCaseFitsBand rows origin sign T pair) →
        halfSixOptimalBandRepairDebit rows origin sign T span ≤
          halfSixChosenBandRepairDebit rows origin sign T span other := by
  obtain ⟨chosen, valid, value, optimal⟩ := exists_optimal_sourceCaseDebit
    (halfSixSignedOppositeCases rows) Prod.fst (fun i => min L (2 * T) * (rows i).length)
    (oppositeCasePhaseCharge rows origin sign) (halfSixOppositeCaseFitsBand rows origin sign T)
  have exactDebit : halfSixChosenBandRepairDebit rows origin sign T span chosen =
      halfSixOptimalBandRepairDebit rows origin sign T span := by
    rw [halfSixChosenBandRepairDebit_eq_sourceCaseDebit, value]
    rfl
  refine ⟨chosen, valid, exactDebit, fun other admissible => ?_⟩
  rw [← exactDebit, halfSixChosenBandRepairDebit_eq_sourceCaseDebit, halfSixChosenBandRepairDebit_eq_sourceCaseDebit]
  exact Nat.add_le_add_left (optimal other admissible) _

theorem halfSixOptimalBandRepairDebit_le_exceptional {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ) :
    halfSixOptimalBandRepairDebit rows origin sign T span ≤
      halfSixExceptionalRepairDebit rows origin sign T span := by
  obtain ⟨_, _, _, best⟩ := exists_optimal_halfSixChosenBandRepairDebit rows origin sign T span
  exact best (halfSixOppositeCaseFitsBand rows origin sign T) (fun _ _ hit => hit)

local notation "Before" => SourceAudit.BeforeIn

/-- At fixed origins and signs the smallest selectable hybrid debit
can be used in the same sparse half-six cleaning theorem. -/
theorem regularization_list_output_average_half_six_of_optimal_band_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixOptimalBandRepairDebit rows origin sign T span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨chosen, valid, eq, _⟩ := exists_optimal_halfSixChosenBandRepairDebit rows origin sign T span
  apply regularization_list_output_average_half_six_of_chosen_band_debit rows simple half positive
    origin sign T span chosen (fun pair _ hit => valid pair hit) rowSupport mass degree
  rw [eq]
  exact debit

end OnlineReachabilityPreservers
