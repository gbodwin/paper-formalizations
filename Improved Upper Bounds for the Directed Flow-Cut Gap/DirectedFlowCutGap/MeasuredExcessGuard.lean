import DirectedFlowCutGap.BinaryExcessGuard
import DirectedFlowCutGap.MeasuredExcessSum
import DirectedFlowCutGap.MeasuredMandatoryMask
import DirectedFlowCutGap.PaidMaskCount

/-! Check the refined surplus condition on the parsed binary fields, with
the same original adjacency, rational weights and mandatory-arc test. -/
namespace DirectedFlowCutGap.MeasuredExcessGuard

open scoped NNRat
open BinaryArithmetic (value)
open BinaryRational (StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (mandatory)
open MeasuredUnitBudgetPreparation (arcMass arcMass_bounds arcMass_value)
open MeasuredCommonQuotaPreparation (massWidth)
open BinaryExcessGuard (factorBits factorBits_spec finish finish_accepts finish_paid)

def run {n : Nat} (A : Adjacency n) (w : Weights n) : Bool × Nat :=
  let vertices := BinaryNaturalView.encode n
  let total := arcMass A w
  let mandatoryMask := MeasuredMandatoryMask.scan A w total.1
  let count := PaidMaskCount.run mandatoryMask.1
  let factor := factorBits vertices.1
  let excess := MeasuredExcessSum.scan A w mandatoryMask.1 factor.1
  let result := finish vertices.1 count.1 factor.1 total.1 excess.1
  (result.1, vertices.2 + total.2 + mandatoryMask.2 + count.2 + factor.2 + excess.2 + result.2 + 6)

private def comparisonWidth (n width : Nat) : Nat :=
  n*n*(2*(width+2)+1+1)+1 + massWidth n width + n*n + width + 5

def budget (n width : Nat) : Nat :=
  16 * (width+1)^2 + BinaryFractionalRows.sumBound (n*n) width +
    MeasuredMandatoryMask.budget n width (massWidth n width) + PaidMaskCount.budget n +
    (16*(width+1)+2) + MeasuredExcessSum.budget n (width+2) +
    BinaryExcessGuard.budget (comparisonWidth n width) + 6

theorem run_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    ((run A w).1 = true ↔ SurplusExcess.admitted A w (SurplusExcessWire.ceiling n)) ∧
      (run A w).2 ≤ budget n width := by
  let vertices := BinaryNaturalView.encode n
  let total := arcMass A w
  let mandatoryMask := MeasuredMandatoryMask.scan A w total.1
  let count := PaidMaskCount.run mandatoryMask.1
  let factor := factorBits vertices.1
  let excess := MeasuredExcessSum.scan A w mandatoryMask.1 factor.1
  have vertexValue : value vertices.1 = n := BinaryNaturalView.encode_value n
  have vertexFit : vertices.1.length ≤ width := by
    simpa only [vertices, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using size
  have vertexFee : vertices.2 ≤ 16*(width+1)^2 :=
    (BinaryNaturalView.encode_paid n).trans (by gcongr)
  have exact : (decode total.1).value = originalTotal A w := arcMass_value A w
  obtain ⟨totalFit, totalFee⟩ := arcMass_bounds A w one fits
  obtain ⟨maskValue, maskFee⟩ := MeasuredMandatoryMask.scan_spec A w total.1 exact one fits totalFit
  obtain ⟨countValue, countFit, countFee⟩ := PaidMaskCount.run_spec mandatoryMask.1
  change value count.1 = (MeasuredCommonArcs.maskSupport mandatoryMask.1).card at countValue
  rw [maskValue] at countValue
  obtain ⟨factorValue, factorFit, factorFee⟩ := factorBits_spec vertices.1 one vertexFit
  have fractionFactor : (value factor.1 : ℚ≥0) = BinarySurplusExcess.factor n := by
    rw [factorValue, vertexValue]
    simp [BinarySurplusExcess.factor]
  obtain ⟨excessValue, excessFit, excessFee⟩ :=
    MeasuredExcessSum.scan_spec A w mandatoryMask.1 factor.1 (show 1 ≤ width+2 by omega)
      factorFit (fun e => BinaryFractionalWalkBounds.stored_mono (fits e) (Nat.le_add_right _ _))
  change (decode excess.1).value =
    ∑ e ∈ Finset.univ \ MeasuredCommonArcs.maskSupport mandatoryMask.1,
      ((value factor.1 : ℚ≥0) * originalWeight A w e - 1) at excessValue
  rw [maskValue, fractionFactor] at excessValue
  have compared : (finish vertices.1 count.1 factor.1 total.1 excess.1).2 ≤
      BinaryExcessGuard.budget (comparisonWidth n width) := by
    apply finish_paid
    · unfold comparisonWidth
      omega
    · exact vertexFit.trans (by unfold comparisonWidth; omega)
    · exact countFit.trans (by unfold comparisonWidth; omega)
    · exact factorFit.trans (by unfold comparisonWidth; omega)
    · exact BinaryFractionalWalkBounds.stored_mono totalFit (by unfold comparisonWidth massWidth; omega)
    · exact BinaryFractionalWalkBounds.stored_mono excessFit (by unfold comparisonWidth; omega)
  refine ⟨?_, ?_⟩
  · change (finish vertices.1 count.1 factor.1 total.1 excess.1).1 = true ↔ _
    rw [finish_accepts, vertexValue, countValue, exact, fractionFactor, excessValue]
    exact (BinarySurplusExcess.scaledBound_iff A w).symm
  · change vertices.2 + total.2 + mandatoryMask.2 + count.2 + factor.2 + excess.2 +
      (finish vertices.1 count.1 factor.1 total.1 excess.1).2 + 6 ≤ budget n width
    change total.2 ≤ _ at totalFee
    change mandatoryMask.2 ≤ _ at maskFee
    change count.2 ≤ _ at countFee
    change factor.2 ≤ _ at factorFee
    change excess.2 ≤ _ at excessFee
    unfold budget massWidth
    omega
end DirectedFlowCutGap.MeasuredExcessGuard
