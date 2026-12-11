import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricBand
import OnlineReachabilityPreservers.HalfSixShiftedReflectionOptimalRowwiseBandDebit

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

private abbrev Case (n r : ℕ) := Fin r × Fin r × Fin n × Fin n

private noncomputable def asymmetricCaseCharge {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (pair : Case n r) : ℕ :=
  halfSixSignedOppositePairDebitOn rows origin sign {pair}

private theorem halfSixAsymmetricBandRepairDebit_eq_sourceCaseDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (head tail : Fin r → ℕ) (span : ℕ) (chosen : Case n r → Prop) :
    halfSixAsymmetricBandRepairDebit rows origin sign head tail span chosen =
      (∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
      halfSixSignedLongCornerDebit rows L span +
      sourceCaseDebit (halfSixSignedOppositeCases rows) Prod.fst
        (fun i => min L (head i + tail i) * (rows i).length) (asymmetricCaseCharge rows origin sign) chosen := by
  unfold halfSixAsymmetricBandRepairDebit sourceCaseDebit
  rw [← Nat.add_assoc]
  congr 1
  congr 1
  let active := (filter chosen (halfSixSignedOppositeCases rows)).image Prod.fst
  change (∑ i, min L (head i + tail i) * (if i ∈ active then rows i else []).length) =
    ∑ i ∈ active, min L (head i + tail i) * (rows i).length
  calc
    _ = ∑ i, if i ∈ active then min L (head i + tail i) * (rows i).length else 0 := by
      apply sum_congr rfl
      intro i _
      split <;> simp_all
    _ = _ := by rw [← sum_filter, filter_univ_mem]

/-- Minimum charge from one source when its two widths are fixed. -/
noncomputable def halfSixSourceDebitAtAsymmetricWidths {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (source : Fin r) (widths : ℕ × ℕ) : ℕ :=
  let cases := halfSixSignedOppositeCases rows
  let fit := halfSixOppositeCaseFitsAsymmetricBand rows origin sign (fun _ => widths.1) (fun _ => widths.2)
  let weight := asymmetricCaseCharge rows origin sign
  min (min L (widths.1 + widths.2) * (rows source).length)
    (∑ a ∈ cases.filter (fun a => a.1 = source ∧ fit a), weight a) +
    ∑ a ∈ cases.filter (fun a => a.1 = source ∧ ¬fit a), weight a

private theorem asymmetricFits_congr_source {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (head tail head' tail' : Fin r → ℕ) (a : Case n r)
    (left : head a.1 = head' a.1) (right : tail a.1 = tail' a.1) :
    halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail a =
      halfSixOppositeCaseFitsAsymmetricBand rows origin sign head' tail' a := by
  rcases a with ⟨i,j,x,y⟩
  simp only [halfSixOppositeCaseFitsAsymmetricBand, halfSixOppositeCaseFitsAsymmetricReflection, left, right]

/-- At fixed widths choose either the source band or its individually
marked fitted cases, and always pay for the exceptional cases. -/
theorem exists_optimal_halfSixAsymmetricBand_at_widths {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (head tail : Fin r → ℕ) (span : ℕ) :
    let corner := (∑ i, let clipped := min (min L span) (rows i).length
      clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
      halfSixSignedLongCornerDebit rows L span
    let cost := corner + ∑ i, halfSixSourceDebitAtAsymmetricWidths rows origin sign i (head i, tail i)
    ∃ chosen : Case n r → Prop,
      (∀ pair, chosen pair → halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail pair) ∧
      halfSixAsymmetricBandRepairDebit rows origin sign head tail span chosen = cost ∧
      ∀ other : Case n r → Prop,
        (∀ pair ∈ halfSixSignedOppositeCases rows, other pair →
          halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail pair) →
        cost ≤ halfSixAsymmetricBandRepairDebit rows origin sign head tail span other := by
  obtain ⟨chosen, valid, value, optimal⟩ := exists_optimal_sourceCaseDebit
    (halfSixSignedOppositeCases rows) Prod.fst (fun i => min L (head i + tail i) * (rows i).length)
    (asymmetricCaseCharge rows origin sign) (halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail)
  have resolved : sourceCaseDebit (halfSixSignedOppositeCases rows) Prod.fst
        (fun i => min L (head i + tail i) * (rows i).length) (asymmetricCaseCharge rows origin sign) chosen =
      ∑ i, halfSixSourceDebitAtAsymmetricWidths rows origin sign i (head i, tail i) := by
    rw [value]
    apply sum_congr rfl
    intro i _
    unfold halfSixSourceDebitAtAsymmetricWidths
    congr 1
    all_goals
      try apply congrArg (min (min L (head i + tail i) * (rows i).length))
      apply sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [mem_filter]
      by_cases same : a.1 = i
      · rw [asymmetricFits_congr_source rows origin sign head tail (fun _ => head i) (fun _ => tail i) a
          (congrArg head same) (congrArg tail same)]
      · simp only [same, false_and, and_false]
  refine ⟨chosen, valid, ?_, fun other admissible => ?_⟩
  · rw [halfSixAsymmetricBandRepairDebit_eq_sourceCaseDebit, resolved]
  · rw [halfSixAsymmetricBandRepairDebit_eq_sourceCaseDebit, ← resolved]
    exact Nat.add_le_add_left (optimal other admissible) _

private def asymmetricWidths (L : ℕ) : Finset (ℕ × ℕ) :=
  ((range (L + 1)).product (range (L + 1))).filter (fun widths => widths.1 + widths.2 ≤ L)

private theorem mem_asymmetricWidths {L : ℕ} {widths : ℕ × ℕ} :
    widths ∈ asymmetricWidths L ↔ widths.1 + widths.2 ≤ L := by
  constructor
  · intro hit
    exact (mem_filter.mp hit).2
  · intro total
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, total⟩

private theorem asymmetricWidthCosts_nonempty {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (i : Fin r) :
    ((asymmetricWidths L).image (halfSixSourceDebitAtAsymmetricWidths rows origin sign i)).Nonempty :=
  ⟨_, mem_image_of_mem _
    ((mem_asymmetricWidths (widths := (0,0))).mpr (by simp))⟩

/-- Per row, keep widths whose sum is less than the block width.
Larger pairs are interchangeable with a single whole-block band. -/
private def clampAsymmetricWidths (L : ℕ) (widths : ℕ × ℕ) : ℕ × ℕ :=
  if L ≤ widths.1 + widths.2 then (L, 0) else widths

private theorem clampedAsymmetricWidths_mem (L : ℕ) (widths : ℕ × ℕ) :
    clampAsymmetricWidths L widths ∈ asymmetricWidths L := by
  rw [mem_asymmetricWidths, clampAsymmetricWidths]
  split
  · simp
  · omega

private theorem sourceAsymmetricDebit_eq_clamped {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (i : Fin r) (widths : ℕ × ℕ) :
    halfSixSourceDebitAtAsymmetricWidths rows origin sign i (clampAsymmetricWidths L widths) =
      halfSixSourceDebitAtAsymmetricWidths rows origin sign i widths := by
  unfold clampAsymmetricWidths
  split
  next wide =>
    have fit (a : Case n r) :
        halfSixOppositeCaseFitsAsymmetricBand rows origin sign (fun _ => widths.1) (fun _ => widths.2) a := by
      rcases a with ⟨a,b,x,y⟩
      exact Or.inl wide
    have fitClamp (a : Case n r) :
        halfSixOppositeCaseFitsAsymmetricBand rows origin sign (fun _ => L) (fun _ => 0) a := by
      rcases a with ⟨a,b,x,y⟩
      exact Or.inl (by simp)
    unfold halfSixSourceDebitAtAsymmetricWidths
    simp only [fitClamp, fit, min_eq_left wide, Nat.add_zero, min_self]
  next => rfl

/-- Minimize the charge on each row over the triangular set of width
pairs whose sum is at most the block width. -/
noncomputable def halfSixMinimumAsymmetricBandRepairDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ) : ℕ :=
  (∑ i, let clipped := min (min L span) (rows i).length
    clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped) +
    halfSixSignedLongCornerDebit rows L span +
    ∑ i, ((asymmetricWidths L).image
      (halfSixSourceDebitAtAsymmetricWidths rows origin sign i)).min' (asymmetricWidthCosts_nonempty rows origin sign i)

/-- Some bounded width pair on each row attains the minimum, and
arbitrary larger width pairs cannot yield a smaller debit. -/
theorem exists_minimum_halfSixAsymmetricBandRepairDebit {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ) :
    ∃ (head tail : Fin r → ℕ) (chosen : Case n r → Prop),
      (∀ i, head i + tail i ≤ L) ∧
      (∀ pair, chosen pair → halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail pair) ∧
      halfSixAsymmetricBandRepairDebit rows origin sign head tail span chosen =
        halfSixMinimumAsymmetricBandRepairDebit rows origin sign span ∧
      ∀ (otherHead otherTail : Fin r → ℕ) (other : Case n r → Prop),
        (∀ pair ∈ halfSixSignedOppositeCases rows, other pair →
          halfSixOppositeCaseFitsAsymmetricBand rows origin sign otherHead otherTail pair) →
        halfSixMinimumAsymmetricBandRepairDebit rows origin sign span ≤
          halfSixAsymmetricBandRepairDebit rows origin sign otherHead otherTail span other := by
  have attain (i : Fin r) := mem_image.mp (min'_mem _ (asymmetricWidthCosts_nonempty rows origin sign i))
  choose widths inRange value using attain
  let head : Fin r → ℕ := fun i => (widths i).1
  let tail : Fin r → ℕ := fun i => (widths i).2
  obtain ⟨chosen, valid, exactChosen, _⟩ :=
    exists_optimal_halfSixAsymmetricBand_at_widths rows origin sign head tail span
  refine ⟨head, tail, chosen, fun i => mem_asymmetricWidths.mp (inRange i), valid, ?_, ?_⟩
  · rw [exactChosen, halfSixMinimumAsymmetricBandRepairDebit]
    congr 1
    exact sum_congr rfl fun i _ => value i
  · intro otherHead otherTail other admissible
    obtain ⟨_, _, _, best⟩ :=
      exists_optimal_halfSixAsymmetricBand_at_widths rows origin sign otherHead otherTail span
    apply le_trans _ (best other admissible)
    unfold halfSixMinimumAsymmetricBandRepairDebit
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro i _
    rw [← sourceAsymmetricDebit_eq_clamped rows origin sign i (otherHead i, otherTail i)]
    exact min'_le _ _ (mem_image_of_mem _ (clampedAsymmetricWidths_mem L _))

/-- At fixed origins and signs the best asymmetric pair is no more
expensive than the best symmetric row-dependent tolerance. -/
theorem halfSixMinimumAsymmetricBandRepairDebit_le_rowwise {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ) :
    halfSixMinimumAsymmetricBandRepairDebit rows origin sign span ≤
      halfSixMinimumRowwiseBandRepairDebit rows origin sign span := by
  obtain ⟨_, _, _, _, _, _, best⟩ :=
    exists_minimum_halfSixAsymmetricBandRepairDebit rows origin sign span
  obtain ⟨T, chosen, _, fits, cost, _⟩ :=
    exists_minimum_halfSixRowwiseBandRepairDebit rows origin sign span
  rw [← cost, ← halfSixAsymmetricBandRepairDebit_eq_rowwise]
  exact best T T chosen (fun pair _ on =>
    halfSixOppositeCaseFitsAsymmetricBand_of_twoSided rows origin sign T pair (fits pair on))

/-- The optimized asymmetric debit is an admissible guard for the
sparse half-six cleaner. -/
theorem regularization_list_output_average_half_six_of_minimum_asymmetric_band_debit
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixMinimumAsymmetricBandRepairDebit rows origin sign span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨head, tail, chosen, _, valid, costs, _⟩ :=
    exists_minimum_halfSixAsymmetricBandRepairDebit rows origin sign span
  apply regularization_list_output_average_half_six_of_asymmetric_band_debit rows simple half positive
    origin sign head tail span chosen (fun pair _ hit => valid pair hit) rowSupport mass degree
  rw [costs]
  exact debit

end OnlineReachabilityPreservers
