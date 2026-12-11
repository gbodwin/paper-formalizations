import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricBandExchange
import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricCycleObstruction

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

private abbrev OppositeCase (n r : ℕ) := Fin r × Fin r × Fin n × Fin n

private theorem sum_filter_eq_threshold_group_sum {Case : Type*}
    (support : Finset Case) (threshold weight : Case → ℕ) (accept : ℕ → Prop) :
    (∑ z ∈ support.filter (fun z => accept (threshold z)), weight z) =
      ∑ x ∈ support.image threshold,
        if accept x then ∑ z ∈ support.filter (fun z => threshold z = x), weight z else 0 := by
  let chosen := support.filter (fun z => accept (threshold z))
  have maps (z : Case) (on : z ∈ chosen) : threshold z ∈ support.image threshold :=
    mem_image.mpr ⟨z, (mem_filter.mp on).1, rfl⟩
  calc
    _ = ∑ x ∈ support.image threshold, ∑ z ∈ chosen.filter (fun z => threshold z = x), weight z :=
      (sum_fiberwise_of_maps_to maps weight).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      by_cases accepted : accept x
      · rw [ite_eq_left accepted]
        apply sum_congr _ (fun _ _ => rfl)
        ext z
        simp only [chosen, mem_filter]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · exact fun h => ⟨⟨h.1,h.2.symm ▸ accepted⟩,h.2⟩
      · rw [ite_eq_right accepted]
        apply sum_eq_zero
        intro z on
        exact (accepted ((mem_filter.mp on).2 ▸ (mem_filter.mp (mem_filter.mp on).1).2)).elim

/-- A source row can replace mixed repair by one head and tail band if its
comparisons are each represented by a single threshold and their total
charge at each threshold covers its cheaper band. -/
theorem halfSix_exists_fullAsymmetricBand_le_sourceDebit_of_thresholds {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (source : Fin r) (threshold : OppositeCase n r → ℕ) (head tail : ℕ)
    (fits : ∀ z ∈ halfSixSignedOppositeCases rows, z.1 = source → ∀ h t,
      halfSixOppositeCaseFitsAsymmetricBand rows origin sign (fun _ => h) (fun _ => t) z ↔
        asymmetricThresholdFits L h t (threshold z))
    (price : ∀ x ∈ ((halfSixSignedOppositeCases rows).filter (fun z => z.1 = source)).image threshold,
      (rows source).length * min x (L - x) ≤
        ∑ z ∈ (halfSixSignedOppositeCases rows).filter (fun z => z.1 = source ∧ threshold z = x),
          halfSixSignedOppositePairDebitOn rows origin sign {z}) :
    ∃ h t,
      (∀ z ∈ halfSixSignedOppositeCases rows, z.1 = source →
        halfSixOppositeCaseFitsAsymmetricBand rows origin sign (fun _ => h) (fun _ => t) z) ∧
      min L (h+t) * (rows source).length ≤
        halfSixSourceDebitAtAsymmetricWidths rows origin sign source (head,tail) := by
  let cases := halfSixSignedOppositeCases rows
  let support := cases.filter (fun z => z.1 = source)
  let weight (z : OppositeCase n r) := halfSixSignedOppositePairDebitOn rows origin sign {z}
  let charge (x : ℕ) := ∑ z ∈ support.filter (fun z => threshold z = x), weight z
  have pays (x : ℕ) (on : x ∈ support.image threshold) :
      (rows source).length * min x (L-x) ≤ charge x := by
    convert price x on using 1
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [support, cases, mem_filter, and_assoc]
  obtain ⟨h,t,covers,bound⟩ := exists_fullAsymmetricBand_le_finiteCaseDebit (support.image threshold)
    id charge L head tail (rows source).length pays
  refine ⟨h,t,?_,?_⟩
  · intro z on atSource
    exact (fits z on atSource h t).mpr (covers _ (mem_image_of_mem _ (mem_filter.mpr ⟨on,atSource⟩)))
  let admitted := halfSixOppositeCaseFitsAsymmetricBand rows origin sign (fun _ => head) (fun _ => tail)
  let fitsThreshold := asymmetricThresholdFits L head tail
  have group (select : Prop → Prop) :
      (∑ z ∈ cases.filter (fun z => z.1 = source ∧ select (admitted z)), weight z) =
        ∑ x ∈ support.image threshold, if select (fitsThreshold x) then charge x else 0 := by
    trans ∑ z ∈ support.filter (fun z => select (fitsThreshold (threshold z))), weight z
    · apply sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [support, mem_filter]
      constructor
      · rintro ⟨on,atSource,chosen⟩
        exact ⟨⟨on,atSource⟩,Eq.mp (congrArg select (propext (fits z on atSource head tail))) chosen⟩
      · rintro ⟨⟨on,atSource⟩,chosen⟩
        exact ⟨on,atSource,Eq.mpr (congrArg select (propext (fits z on atSource head tail))) chosen⟩
    · exact sum_filter_eq_threshold_group_sum support threshold weight (fun x => select (fitsThreshold x))
  have complement : (∑ x ∈ support.image threshold,
      @ite ℕ (¬fitsThreshold x) (Classical.propDecidable _) (charge x) 0) =
      ∑ x ∈ support.image threshold, if fitsThreshold x then 0 else charge x := by
    apply sum_congr rfl
    intro x _
    by_cases fit : fitsThreshold x <;> simp [fit]
  change _ ≤ min (min L (head+tail) * (rows source).length)
    (∑ z ∈ cases.filter (fun z => z.1 = source ∧ admitted z), weight z) +
      ∑ z ∈ cases.filter (fun z => z.1 = source ∧ ¬admitted z), weight z
  have fitted := group id
  simp only [id_eq] at fitted bound
  have exceptional : (∑ z ∈ cases.filter (fun z => z.1 = source ∧ ¬admitted z), weight z) =
      ∑ x ∈ support.image threshold, if fitsThreshold x then 0 else charge x := by
    refine Eq.trans ?_ ((group Not).trans complement)
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter]
  rw [fitted, exceptional]
  refine bound.trans_eq ?_
  congr 1
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases fit : asymmetricThresholdFits L head tail x <;> simp [fitsThreshold,fit]

/-- When every source has a threshold representation and each threshold
can pay for its shorter band, the optimized mixed debit is attained by
covering every opposite comparison with bands. -/
theorem halfSix_exists_fullAsymmetricBand_attaining_minimum_of_thresholds {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (threshold : OppositeCase n r → ℕ) (span : ℕ)
    (fits : ∀ z ∈ halfSixSignedOppositeCases rows, ∀ h t,
      halfSixOppositeCaseFitsAsymmetricBand rows origin sign (fun _ => h) (fun _ => t) z ↔
        asymmetricThresholdFits L h t (threshold z))
    (price : ∀ i x, x ∈ ((halfSixSignedOppositeCases rows).filter (fun z => z.1 = i)).image threshold →
      (rows i).length * min x (L - x) ≤
        ∑ z ∈ (halfSixSignedOppositeCases rows).filter (fun z => z.1 = i ∧ threshold z = x),
          halfSixSignedOppositePairDebitOn rows origin sign {z}) :
    ∃ head tail : Fin r → ℕ,
      (∀ z ∈ halfSixSignedOppositeCases rows,
        halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail z) ∧
      halfSixAsymmetricBandRepairDebit rows origin sign head tail span (fun _ => True) =
        halfSixMinimumAsymmetricBandRepairDebit rows origin sign span := by
  obtain ⟨h,t,chosen,_,chosenFit,chosenDebit,minimal⟩ :=
    exists_minimum_halfSixAsymmetricBandRepairDebit rows origin sign span
  have localBands (i : Fin r) := halfSix_exists_fullAsymmetricBand_le_sourceDebit_of_thresholds
    rows origin sign i threshold (h i) (t i) (fun z on _ => fits z on) (price i)
  choose head tail covers fee using localBands
  have allFit (z : OppositeCase n r) (on : z ∈ halfSixSignedOppositeCases rows) :
      halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail z := by
    rw [asymmetricFits_congr_source rows origin sign head tail
      (fun _ => head z.1) (fun _ => tail z.1) z rfl rfl]
    exact covers z.1 z on rfl
  have everything : halfSixAsymmetricBandRepairDebit rows origin sign head tail span (fun _ => True) ≤
      halfSixMinimumAsymmetricBandRepairDebit rows origin sign span := by
    obtain ⟨_,_,_,best⟩ := exists_optimal_halfSixAsymmetricBand_at_widths rows origin sign h t span
    have original := best chosen (fun z _ on => chosenFit z on)
    rw [chosenDebit] at original
    apply le_trans _ original
    unfold halfSixAsymmetricBandRepairDebit
    have outside : halfSixOppositeCasesOutside rows (fun _ => True) = ∅ := by
      ext z
      simp [halfSixOppositeCasesOutside]
    rw [outside]
    simp only [halfSixSignedOppositePairDebitOn, sum_empty, Nat.add_zero]
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro i _
    refine (Nat.mul_le_mul_left _ ?_).trans (fee i)
    by_cases on : i ∈ halfSixSourceRowsForBand rows (fun _ => True) <;>
      simp [halfSixRowsForBand,on]
  exact ⟨head,tail,allFit,le_antisymm everything (minimal head tail (fun _ => True) (fun z on _ => allFit z on))⟩

/-- The reflected threshold of an equal-gap opposite comparison. -/
def halfSixReflectedCaseThreshold {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (pair : OppositeCase n r) : ℕ :=
  let ⟨i,j,x,_⟩ := pair
  L-1-(((rows i).idxOf x + (origin i).val) + ((rows j).idxOf x + (origin j).val)) % L

/-- Equal-gap opposite comparisons with opposite signs provide exactly
the thresholds needed for the full-band optimizer. -/
theorem halfSix_exists_fullAsymmetricBand_attaining_minimum_of_equal_gaps {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ)
    (positive : 0 < L)
    (geometry : ∀ i j x y, (i,j,x,y) ∈ halfSixSignedOppositeCases rows →
      sign i ≠ sign j ∧ (rows i).idxOf y - (rows i).idxOf x = (rows j).idxOf x - (rows j).idxOf y)
    (price : ∀ i x, x ∈ ((halfSixSignedOppositeCases rows).filter (fun z => z.1 = i)).image
        (halfSixReflectedCaseThreshold rows origin) →
      (rows i).length * min x (L - x) ≤
        ∑ z ∈ (halfSixSignedOppositeCases rows).filter
            (fun z => z.1 = i ∧ halfSixReflectedCaseThreshold rows origin z = x),
          halfSixSignedOppositePairDebitOn rows origin sign {z}) :
    ∃ head tail : Fin r → ℕ,
      (∀ z ∈ halfSixSignedOppositeCases rows,
        halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail z) ∧
      halfSixAsymmetricBandRepairDebit rows origin sign head tail span (fun _ => True) =
        halfSixMinimumAsymmetricBandRepairDebit rows origin sign span := by
  apply halfSix_exists_fullAsymmetricBand_attaining_minimum_of_thresholds rows origin sign
    (halfSixReflectedCaseThreshold rows origin) span _ price
  intro z on h t
  rcases z with ⟨i,j,x,y⟩
  obtain ⟨opposite,gap⟩ := geometry i j x y on
  have orders : i ≠ j ∧ SourceAudit.BeforeIn rows i x y ∧ SourceAudit.BeforeIn rows j y x := by
    simpa only [halfSixSignedOppositeCases, mem_filter, mem_univ, true_and] using on
  exact halfSixOppositeCaseFitsAsymmetricBand_iff_of_equal_gap rows origin sign
    (fun _ => h) (fun _ => t) i j x y positive opposite orders.2.1.2.2.le orders.2.2.2.2.le gap

end OnlineReachabilityPreservers
