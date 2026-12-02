import DirectedFlowCutGap.MeasuredExcessGuard
import DirectedFlowCutGap.MeasuredSurplusWithGuard

/-! Preserve the short original guard. Run the metered excess comparison
only when that guard refuses the graph. -/
namespace DirectedFlowCutGap.MeasuredSurplusExcessPreparation

open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (mandatory)
open MeasuredUnitBudgetPreparation (arcMass arcMass_bounds arcMass_value)
open MeasuredCommonQuotaPreparation (massWidth)
open NormalizedSurplusQuota (Band cuts)
open SurplusExcessWire (Accepted)

def guard {n : Nat} (A : Adjacency n) (w : Weights n)
    (vertices count : Bits) (total : Fraction) : Bool × Nat :=
  let early := BinarySurplusGuard.run vertices count total
  if early.1 then (true, early.2 + 3) else
    let fallback := MeasuredExcessGuard.run A w
    (fallback.1, early.2 + fallback.2 + 3)

def prepare {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × Nat :=
  MeasuredSurplusWithGuard.prepareWith A w (guard A w)

private def originalWidth (n width : Nat) : Nat := width + n*n + massWidth n width
private def guardBudget (n width : Nat) : Nat :=
  BinarySurplusGuard.budget (originalWidth n width) + MeasuredExcessGuard.budget n width + 3

def budget (n width : Nat) : Nat :=
  MeasuredSurplusWithGuard.budgetWith n width (guardBudget n width)

theorem prepare_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).1 = (if Accepted A w then some (cuts A w) else none) ∧
      (prepare A w).2 ≤ budget n width := by
  apply MeasuredSurplusWithGuard.prepareWith_spec A w (guard A w) (Accepted A w)
      (guardBudget n width) one size fits
  · let vertices := BinaryNaturalView.encode n
    let total := arcMass A w
    let mask := MeasuredMandatoryMask.scan A w total.1
    let count := PaidMaskCount.run mask.1
    let early := BinarySurplusGuard.run vertices.1 count.1 total.1
    have verticesValue : value vertices.1 = n := BinaryNaturalView.encode_value n
    have vertexFit : vertices.1.length ≤ width := by
      simpa only [vertices, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using size
    have exact : (decode total.1).value = originalTotal A w := arcMass_value A w
    obtain ⟨totalFit, _⟩ := arcMass_bounds A w one fits
    obtain ⟨maskValue, _⟩ := MeasuredMandatoryMask.scan_spec A w total.1 exact one fits totalFit
    obtain ⟨countValue, countFit, _⟩ := PaidMaskCount.run_spec mask.1
    change value count.1 = (MeasuredCommonArcs.maskSupport mask.1).card at countValue
    rw [maskValue] at countValue
    have oldAccepted : early.1 = true ↔ Band n (originalTotal A w) (mandatory A w).card := by
      unfold early
      rw [BinarySurplusGuard.run_accepts, verticesValue, countValue, exact]
    have oldPaid : early.2 ≤ BinarySurplusGuard.budget (originalWidth n width) := by
      apply BinarySurplusGuard.run_paid
      · exact vertexFit.trans (by unfold originalWidth; omega)
      · exact countFit.trans (by unfold originalWidth; omega)
      · exact BinaryFractionalWalkBounds.stored_mono totalFit (by unfold originalWidth massWidth; omega)
    obtain ⟨newAccepted, newPaid⟩ := MeasuredExcessGuard.run_spec A w one size fits
    change ((guard A w vertices.1 count.1 total.1).1 = true ↔ Accepted A w) ∧
      (guard A w vertices.1 count.1 total.1).2 ≤ guardBudget n width
    have reached : guard A w vertices.1 count.1 total.1 =
        if early.1 then (true, early.2 + 3) else
          ((MeasuredExcessGuard.run A w).1, early.2 + (MeasuredExcessGuard.run A w).2 + 3) := rfl
    rw [reached]
    by_cases positive : early.1 = true
    · rw [ite_eq_left positive]
      refine ⟨⟨fun _ => Or.inl (oldAccepted.mp positive), fun _ => rfl⟩, ?_⟩
      change early.2 + 3 ≤ guardBudget n width
      exact Nat.add_le_add_right (oldPaid.trans (Nat.le_add_right _ _)) 3
    · rw [ite_eq_right positive]
      have outside := fun yes => positive (oldAccepted.mpr yes)
      refine ⟨newAccepted.trans ⟨Or.inr, fun inside => inside.resolve_left outside⟩, ?_⟩
      change early.2 + (MeasuredExcessGuard.run A w).2 + 3 ≤ guardBudget n width
      exact Nat.add_le_add_right (Nat.add_le_add oldPaid newPaid) 3
  · exact fun accepted => (SurplusExcessWire.family_spec A w accepted).2.1

end DirectedFlowCutGap.MeasuredSurplusExcessPreparation
