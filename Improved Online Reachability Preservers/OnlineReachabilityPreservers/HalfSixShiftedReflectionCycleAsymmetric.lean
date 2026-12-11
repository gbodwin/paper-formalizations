import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricBand
import OnlineReachabilityPreservers.HalfSixShiftedReflectionCycleMinima

namespace OnlineReachabilityPreservers.PaddedReflectionCycle

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- One residue at the head of each block, together with the previously
specified rowwise tolerances at the tails. -/
def asymmetricWitnessHead : Fin 4 → ℕ := fun _ => 1

private theorem asymmetricCycleForward_arithmetic :
    ∀ (e : Fin 4) (a b : Fin 16), a < b →
    let i := (cycleEdges e).1
    let j := (cycleEdges e).2
    let lowI := (cycleBases e).1 + a.val
    let highI := (cycleBases e).1 + b.val
    let lowJ := (cycleBases e).2 + (15 - b.val)
    let highJ := (cycleBases e).2 + (15 - a.val)
    let t := signedComparisonTailWidth (witnessOrigins i) (witnessOrigins j)
      (witnessSigns i) (witnessSigns j) lowI highI lowJ highJ
    highI - lowI = highJ - lowJ ∧ (t ≤ witnessTolerance i ∨ 10 - t ≤ asymmetricWitnessHead i) := by
  decide +kernel

private theorem asymmetricCycleBackward_arithmetic :
    ∀ (e : Fin 4) (a b : Fin 16), a < b →
    let i := (cycleEdges e).1
    let j := (cycleEdges e).2
    let lowI := (cycleBases e).1 + a.val
    let highI := (cycleBases e).1 + b.val
    let lowJ := (cycleBases e).2 + (15 - b.val)
    let highJ := (cycleBases e).2 + (15 - a.val)
    let t := signedComparisonTailWidth (witnessOrigins j) (witnessOrigins i)
      (witnessSigns j) (witnessSigns i) lowJ highJ lowI highI
    highJ - lowJ = highI - lowI ∧ (t ≤ witnessTolerance j ∨ 10 - t ≤ asymmetricWitnessHead j) := by
  decide +kernel

/-- On the four-cycle every opposite case is covered by the head and
tail widths of its source row. -/
theorem paddedCycle_asymmetricBandFits :
    ∀ z ∈ halfSixSignedOppositeCases paddedCycleRows,
      halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows witnessOrigins witnessSigns
        asymmetricWitnessHead witnessTolerance z := by
  apply paddedCycleOppositeCases_induction
  · intro e a b order
    obtain ⟨_,_,ha,ka⟩ := cycleLabel_indices e a
    obtain ⟨_,_,hb,kb⟩ := cycleLabel_indices e b
    unfold halfSixOppositeCaseFitsAsymmetricBand
    dsimp only
    rw [ha, hb, ka, kb]
    exact Or.inr (Or.inl (asymmetricCycleForward_arithmetic e a b order))
  · intro e a b order
    obtain ⟨_,_,ha,ka⟩ := cycleLabel_indices e a
    obtain ⟨_,_,hb,kb⟩ := cycleLabel_indices e b
    unfold halfSixOppositeCaseFitsAsymmetricBand
    dsimp only
    rw [ha, hb, ka, kb]
    exact Or.inr (Or.inl (asymmetricCycleBackward_arithmetic e a b order))

set_option maxRecDepth 65536 in
/-- The asymmetric band's debit is at most 330. The best possible
two-sided rowwise debit on the same input is 394. -/
theorem paddedCycle_asymmetricBandDebit_le :
    halfSixAsymmetricBandRepairDebit paddedCycleRows witnessOrigins witnessSigns asymmetricWitnessHead
      witnessTolerance 0 (fun _ => True) ≤ 330 := by
  have outside : halfSixOppositeCasesOutside paddedCycleRows (fun _ => True) = ∅ := by
    ext a
    simp [halfSixOppositeCasesOutside]
  have lengths : (∑ i, min 10 (asymmetricWitnessHead i + witnessTolerance i) *
      (paddedCycleRows i).length) = 330 := by
    decide +kernel
  unfold halfSixAsymmetricBandRepairDebit
  rw [paddedCycleRows_longCornerDebit, outside]
  simp only [Nat.min_zero, Nat.zero_min, Nat.zero_mul, Nat.zero_div, Nat.mul_zero, Nat.add_zero,
    sum_const_zero, Nat.zero_add, halfSixSignedOppositePairDebitOn, sum_empty]
  rw [← lengths]
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (halfSixRowsForBand_length_le paddedCycleRows (fun _ => True) i)

set_option maxRecDepth 65536 in
/-- Asymmetric bands give a factor-seven retained family on the same
four-cycle, within the original budgets and all four output-average caps. -/
theorem paddedCycle_asymmetricBand_capped :
    ∃ v ≤ 69, ∃ q ≤ 40, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      19 ≤ (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ 133 ∧
      listOutputAverageCaps clean := by
  have e := paddedCycle_asymmetricBandDebit_le
  have result := regularization_list_output_average_half_six_of_asymmetric_band_debit
    (p := 40) (D := 2) (retention := 7) paddedCycleRows paddedCycleRows_nodup
    (paddedCycleRows_halfFree 6) (by decide) witnessOrigins witnessSigns asymmetricWitnessHead witnessTolerance
    0 (fun _ => True) (fun z on _ => paddedCycle_asymmetricBandFits z on)
    (by decide +kernel) (by rw [paddedCycleRows_mass]; decide) paddedCycleRows_degree (by
      dsimp only
      rw [paddedCycleRows_mass]
      have reduced : (halfSixAsymmetricBandRepairDebit paddedCycleRows witnessOrigins witnessSigns
        asymmetricWitnessHead witnessTolerance 0 (fun _ => True) : ℚ) ≤ 330 := by exact_mod_cast e
      change (133 : ℚ) + 7 *
        ((halfSixAsymmetricBandRepairDebit paddedCycleRows witnessOrigins witnessSigns
          asymmetricWitnessHead witnessTolerance 0 (fun _ => True) : ℚ) / 10 + 80) ≤ 931
      linarith)
  obtain ⟨v, hv, q, hq, clean, simple, half, plenty, bounded, caps⟩ := result
  rw [paddedCycleRows_mass] at plenty bounded
  exact ⟨v, hv, q, hq, clean, simple, half, by omega, bounded, caps⟩

end OnlineReachabilityPreservers.PaddedReflectionCycle
