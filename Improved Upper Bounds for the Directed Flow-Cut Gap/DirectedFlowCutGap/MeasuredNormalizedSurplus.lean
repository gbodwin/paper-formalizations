import DirectedFlowCutGap.MeasuredSurplusWithGuard

/-! The existing mandatory-arc surplus preparation uses the original
binary guard and the shared verified quota construction. -/
namespace DirectedFlowCutGap.MeasuredNormalizedSurplus

open BinaryArithmetic (value)
open BinaryRational (StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (mandatory)
open MeasuredUnitBudgetPreparation (arcMass arcMass_bounds arcMass_value)
open MeasuredCommonQuotaPreparation (massWidth)
open NormalizedSurplusQuota (Band cuts cuts_spec)

def prepare {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × Nat :=
  MeasuredSurplusWithGuard.prepareWith A w BinarySurplusGuard.run

private def guardWidth (n width : Nat) : Nat := width + n*n + massWidth n width

def budget (n width : Nat) : Nat :=
  MeasuredSurplusWithGuard.budgetWith n width (BinarySurplusGuard.budget (guardWidth n width))

theorem prepare_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).1 = (if Band n (originalTotal A w) (mandatory A w).card then some (cuts A w) else none) ∧
      (prepare A w).2 ≤ budget n width := by
  apply MeasuredSurplusWithGuard.prepareWith_spec A w BinarySurplusGuard.run
      (Band n (originalTotal A w) (mandatory A w).card)
      (BinarySurplusGuard.budget (guardWidth n width)) one size fit
  · let vertices := BinaryNaturalView.encode n
    let total := arcMass A w
    let mask := MeasuredMandatoryMask.scan A w total.1
    let count := PaidMaskCount.run mask.1
    have numeric : value vertices.1 = n := BinaryNaturalView.encode_value n
    have sized : vertices.1.length ≤ width := by
      simpa only [vertices, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using size
    have exact : (decode total.1).value = originalTotal A w := arcMass_value A w
    obtain ⟨totalFit, _⟩ := arcMass_bounds A w one fit
    obtain ⟨support, _⟩ := MeasuredMandatoryMask.scan_spec A w total.1 exact one fit totalFit
    obtain ⟨countValue, countFit, _⟩ := PaidMaskCount.run_spec mask.1
    change value count.1 = (MeasuredCommonArcs.maskSupport mask.1).card at countValue
    rw [support] at countValue
    refine ⟨?_, ?_⟩
    · change (BinarySurplusGuard.run vertices.1 count.1 total.1).1 = true ↔ _
      rw [BinarySurplusGuard.run_accepts, numeric, countValue, exact]
    · apply BinarySurplusGuard.run_paid
      · exact sized.trans (by unfold guardWidth; omega)
      · exact countFit.trans (by unfold guardWidth; omega)
      · exact BinaryFractionalWalkBounds.stored_mono totalFit (by unfold guardWidth massWidth; omega)
  · exact fun inside => (cuts_spec A w inside).2.1

end DirectedFlowCutGap.MeasuredNormalizedSurplus
