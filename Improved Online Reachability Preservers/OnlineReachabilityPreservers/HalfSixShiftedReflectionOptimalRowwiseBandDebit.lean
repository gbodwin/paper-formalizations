import OnlineReachabilityPreservers.HalfSixShiftedReflectionOptimalBandDebit

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

private abbrev OppositeCase (n r : ℕ) := Fin r × Fin r × Fin n × Fin n

private noncomputable def casePhaseCharge {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (pair : OppositeCase n r) : ℕ :=
  halfSixSignedOppositePairDebitOn rows origin sign {pair}

private theorem halfSixRowwiseBandRepairDebit_eq_sourceCaseDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (tolerance : Fin r → ℕ) (span : ℕ) (chosen : OppositeCase n r → Prop) :
    halfSixRowwiseBandRepairDebit rows origin sign tolerance span chosen =
      (∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
      halfSixSignedLongCornerDebit rows L span +
      sourceCaseDebit (halfSixSignedOppositeCases rows) Prod.fst
        (fun i => min L (2 * tolerance i) * (rows i).length) (casePhaseCharge rows origin sign) chosen := by
  unfold halfSixRowwiseBandRepairDebit sourceCaseDebit
  rw [← Nat.add_assoc]
  congr 1
  congr 1
  let active := (filter chosen (halfSixSignedOppositeCases rows)).image Prod.fst
  change (∑ i, min L (2 * tolerance i) * (if i ∈ active then rows i else []).length) =
    ∑ i ∈ active, min L (2 * tolerance i) * (rows i).length
  calc
    _ = ∑ i, if i ∈ active then min L (2 * tolerance i) * (rows i).length else 0 := by
      apply sum_congr rfl
      intro i _
      split <;> simp_all
    _ = _ := by rw [← sum_filter, filter_univ_mem]

/-- Minimum opposition charge for one source at its prescribed tolerance.
Corner charges are accounted for separately. -/
noncomputable def halfSixSourceDebitAtTolerance {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (source : Fin r) (tolerance : ℕ) : ℕ :=
  let cases := halfSixSignedOppositeCases rows
  let fit := halfSixOppositeCaseFitsRowwiseBand rows origin sign (fun _ => tolerance)
  let weight := casePhaseCharge rows origin sign
  min (min L (2 * tolerance) * (rows source).length)
    (∑ a ∈ cases.filter (fun a => a.1 = source ∧ fit a), weight a) +
    ∑ a ∈ cases.filter (fun a => a.1 = source ∧ ¬fit a), weight a

theorem exists_optimal_halfSixRowwiseBand_at_tolerances {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (tolerance : Fin r → ℕ) (span : ℕ) :
    let corner := (∑ i, let clipped := min (min L span) (rows i).length
      clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
      halfSixSignedLongCornerDebit rows L span
    let cost := corner + ∑ i, halfSixSourceDebitAtTolerance rows origin sign i (tolerance i)
    ∃ chosen : Fin r × Fin r × Fin n × Fin n → Prop,
      (∀ pair, chosen pair → halfSixOppositeCaseFitsRowwiseBand rows origin sign tolerance pair) ∧
      halfSixRowwiseBandRepairDebit rows origin sign tolerance span chosen = cost ∧
      ∀ other : Fin r × Fin r × Fin n × Fin n → Prop,
        (∀ pair ∈ halfSixSignedOppositeCases rows, other pair →
          halfSixOppositeCaseFitsRowwiseBand rows origin sign tolerance pair) →
        cost ≤ halfSixRowwiseBandRepairDebit rows origin sign tolerance span other := by
  obtain ⟨chosen, valid, value, optimal⟩ := exists_optimal_sourceCaseDebit
    (halfSixSignedOppositeCases rows) Prod.fst (fun i => min L (2 * tolerance i) * (rows i).length)
    (casePhaseCharge rows origin sign) (halfSixOppositeCaseFitsRowwiseBand rows origin sign tolerance)
  have resolved : sourceCaseDebit (halfSixSignedOppositeCases rows) Prod.fst
        (fun i => min L (2 * tolerance i) * (rows i).length) (casePhaseCharge rows origin sign) chosen =
      ∑ i, halfSixSourceDebitAtTolerance rows origin sign i (tolerance i) := by
    rw [value]
    apply sum_congr rfl
    intro i _
    unfold halfSixSourceDebitAtTolerance
    congr 1
    all_goals
      try apply congrArg (min (min L (2 * tolerance i) * (rows i).length))
      apply sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [mem_filter]
      by_cases same : a.1 = i
      · have eq : halfSixOppositeCaseFitsRowwiseBand rows origin sign tolerance a =
            halfSixOppositeCaseFitsRowwiseBand rows origin sign (fun _ => tolerance i) a := by
          simp only [halfSixOppositeCaseFitsRowwiseBand, same]
        rw [eq]
      · simp only [same, false_and, and_false]
  refine ⟨chosen, valid, ?_, fun other admissible => ?_⟩
  · rw [halfSixRowwiseBandRepairDebit_eq_sourceCaseDebit, resolved]
  · rw [halfSixRowwiseBandRepairDebit_eq_sourceCaseDebit, ← resolved]
    exact Nat.add_le_add_left (optimal other admissible) _

/-- Widths above this first saturated tolerance are unnecessary. -/
def halfSixFirstSaturatedTolerance (L : ℕ) : ℕ := (L + 1) / 2

private theorem firstSaturatedTolerance_saturates (L : ℕ) :
    L ≤ 2 * halfSixFirstSaturatedTolerance L := by
  unfold halfSixFirstSaturatedTolerance
  omega

private theorem fits_at_clamped_tolerance {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (tolerance : Fin r → ℕ) (pair : OppositeCase n r)
    (fit : halfSixOppositeCaseFitsRowwiseBand rows origin sign tolerance pair) :
    halfSixOppositeCaseFitsRowwiseBand rows origin sign
      (fun i => min (tolerance i) (halfSixFirstSaturatedTolerance L)) pair := by
  by_cases small : tolerance pair.1 ≤ halfSixFirstSaturatedTolerance L
  · unfold halfSixOppositeCaseFitsRowwiseBand at fit ⊢
    simpa only [min_eq_left small] using fit
  · right
    change L ≤ 2 * min (tolerance pair.1) (halfSixFirstSaturatedTolerance L)
    rw [min_eq_right (Nat.le_of_not_ge small)]
    exact firstSaturatedTolerance_saturates L

private theorem debit_at_clamped_tolerance {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (tolerance : Fin r → ℕ) (span : ℕ) (chosen : OppositeCase n r → Prop) :
    halfSixRowwiseBandRepairDebit rows origin sign
      (fun i => min (tolerance i) (halfSixFirstSaturatedTolerance L)) span chosen =
      halfSixRowwiseBandRepairDebit rows origin sign tolerance span chosen := by
  unfold halfSixRowwiseBandRepairDebit
  congr 2
  apply sum_congr rfl
  intro i _
  by_cases small : tolerance i ≤ halfSixFirstSaturatedTolerance L
  · simp only [min_eq_left small]
  · have saturates := firstSaturatedTolerance_saturates L
    have wide : L ≤ 2 * tolerance i := by omega
    simp only [min_eq_right (Nat.le_of_not_ge small), min_eq_left saturates, min_eq_left wide]

private theorem toleranceCosts_nonempty {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (i : Fin r) :
    ((range (halfSixFirstSaturatedTolerance L + 1)).image
      (halfSixSourceDebitAtTolerance rows origin sign i)).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_range.mpr (Nat.succ_pos _))⟩

/-- The minimum debit uses, on each row, the best tolerance from zero
through the first saturated tolerance. Corners retain their usual charge. -/
noncomputable def halfSixMinimumRowwiseBandRepairDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ) : ℕ :=
  (∑ i, let clipped := min (min L span) (rows i).length
    clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
    halfSixSignedLongCornerDebit rows L span +
    ∑ i, ((range (halfSixFirstSaturatedTolerance L + 1)).image
      (halfSixSourceDebitAtTolerance rows origin sign i)).min' (toleranceCosts_nonempty rows origin sign i)

theorem exists_minimum_halfSixRowwiseBandRepairDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ) :
    ∃ (tolerance : Fin r → ℕ) (chosen : Fin r × Fin r × Fin n × Fin n → Prop),
      (∀ i, tolerance i ≤ halfSixFirstSaturatedTolerance L) ∧
      (∀ pair, chosen pair → halfSixOppositeCaseFitsRowwiseBand rows origin sign tolerance pair) ∧
      halfSixRowwiseBandRepairDebit rows origin sign tolerance span chosen =
        halfSixMinimumRowwiseBandRepairDebit rows origin sign span ∧
      ∀ (otherTol : Fin r → ℕ) (other : Fin r × Fin r × Fin n × Fin n → Prop),
        (∀ pair ∈ halfSixSignedOppositeCases rows, other pair →
          halfSixOppositeCaseFitsRowwiseBand rows origin sign otherTol pair) →
        halfSixMinimumRowwiseBandRepairDebit rows origin sign span ≤
          halfSixRowwiseBandRepairDebit rows origin sign otherTol span other := by
  have attain (i : Fin r) := mem_image.mp (min'_mem _ (toleranceCosts_nonempty rows origin sign i))
  choose tolerance inRange value using attain
  obtain ⟨chosen, valid, exactChosen, _⟩ :=
    exists_optimal_halfSixRowwiseBand_at_tolerances rows origin sign tolerance span
  refine ⟨tolerance, chosen, fun i => Nat.le_of_lt_succ (mem_range.mp (inRange i)),
    valid, ?_, ?_⟩
  · rw [exactChosen, halfSixMinimumRowwiseBandRepairDebit]
    congr 1
    exact sum_congr rfl fun i _ => value i
  · intro otherTol other admissible
    let clamped (i : Fin r) := min (otherTol i) (halfSixFirstSaturatedTolerance L)
    obtain ⟨_, _, _, best⟩ :=
      exists_optimal_halfSixRowwiseBand_at_tolerances rows origin sign clamped span
    rw [← debit_at_clamped_tolerance rows origin sign otherTol span other]
    apply le_trans _ (best other (fun pair hit covered =>
      fits_at_clamped_tolerance rows origin sign otherTol pair (admissible pair hit covered)))
    unfold halfSixMinimumRowwiseBandRepairDebit
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro i _
    exact min'_le _ _ (mem_image_of_mem _ (mem_range.mpr
      (Nat.lt_succ_of_le (min_le_right (otherTol i) _))))

/-- Allowing separate tolerances can only improve the debit
compared with the optimal comparison choice at a shared tolerance. -/
theorem halfSixMinimumRowwiseBandRepairDebit_le_uniform {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (T span : ℕ) :
    halfSixMinimumRowwiseBandRepairDebit rows origin sign span ≤
      halfSixOptimalBandRepairDebit rows origin sign T span := by
  obtain ⟨_, _, _, _, _, best⟩ := exists_minimum_halfSixRowwiseBandRepairDebit rows origin sign span
  obtain ⟨chosen, valid, exactChosen, _⟩ :=
    exists_optimal_halfSixChosenBandRepairDebit rows origin sign T span
  rw [← exactChosen]
  have budget := best (fun _ => T) chosen (fun pair _ hit => Or.inl (valid pair hit))
  simpa only [halfSixRowwiseBandRepairDebit, halfSixChosenBandRepairDebit, Finset.mul_sum] using budget

/-- The optimized rowwise bound can be used with the same sparse
support and retention inequalities as the other phase-sum cleaners. -/
theorem regularization_list_output_average_half_six_of_minimum_rowwise_band_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixMinimumRowwiseBandRepairDebit rows origin sign span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨tolerance, chosen, _, valid, costs, _⟩ :=
    exists_minimum_halfSixRowwiseBandRepairDebit rows origin sign span
  apply regularization_list_output_average_half_six_of_rowwise_band_debit rows simple half positive
    origin sign tolerance span chosen (fun pair _ hit => valid pair hit) rowSupport mass degree
  rw [costs]
  exact debit

end OnlineReachabilityPreservers
