import DirectedFlowCutGap.AddressedResidualHopCheck

/-! Run the paid residual guard through the addressed unit-distance table. -/
namespace DirectedFlowCutGap.AddressedPaidResidualHop

open scoped NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open ExactFlowCutGap (efg)

def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Adjacency n) × ℕ :=
  let classified := MeasuredCertifiedPaidFactor.prepare A w
  let factor := classified.1.1
  if 0 < factor then
    let paid := RationalFactorTunedResidual.paidMaskWork A w factor
    let reached := AddressedResidualHopCheck.check paid.1.2 (8*factor)
    (if reached.1 then some paid.1.1 else none, classified.2 + paid.2 + reached.2 + 4)
  else (none, classified.2 + 4)

theorem prepare_refines {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (prepare A w).1 = (CertifiedResidualHopGuard.tryMaskWithWork A w).1 := by
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  let paid := RationalFactorTunedResidual.paidMaskWork A w factor
  have exactCheck := (AddressedResidualHopCheck.check_refines paid.1.2 (8*factor)).trans
    (CertifiedResidualHopGuard.checkWithWork_value (EncodedIntegerShortestPaths.graph paid.1.2) (8*factor)).symm
  let reached := AddressedResidualHopCheck.check paid.1.2 (8 * factor)
  let reference := CertifiedResidualHopGuard.checkWithWork (EncodedIntegerShortestPaths.graph paid.1.2) (8*factor)
  change (if 0 < factor then
      (if reached.1 then some paid.1.1 else none, _)
    else (none, _)).1 = (if decide (0 < factor) && reference.1 then some paid.1.1 else none)
  by_cases positive : 0 < factor
  · simp only [positive, ite_true, decide_true, Bool.true_and]
    exact congrArg (fun accepted => if accepted then some paid.1.1 else none) exactCheck
  · simp only [positive, ite_false, decide_false, Bool.false_and, Bool.false_eq_true]

theorem prepare_zero {n : ℕ} (A : Adjacency n) (w : Weights n)
    (zero : (MeasuredCertifiedPaidFactor.prepare A w).1.1 = 0) :
    prepare A w = (none, (MeasuredCertifiedPaidFactor.prepare A w).2 + 4) := by
  simp only [prepare, zero, Nat.lt_irrefl, ite_false]

def budget (n width limit : ℕ) : ℕ :=
  MeasuredCertifiedPaidFactor.budget n width + RationalFactorTunedResidual.paidMaskWorkBudget n width +
    AddressedResidualHopCheck.budget n limit + 4

theorem prepare_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (prepare A w).2 ≤ budget n width (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) := by
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  have factorValue : factor = RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) := by
    simp only [factor, MeasuredCertifiedPaidFactor.prepare_value]
  have factorFits : factor ≤ n := by
    rw [factorValue]
    exact (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
      ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))
  have classified := MeasuredCertifiedPaidFactor.prepare_paid A w positive fits
  have scan := (RationalFactorTunedResidual.paidMaskWork_spec A w factorFits fits).2.2
  have checked := AddressedResidualHopCheck.check_paid (RationalFactorTunedResidual.paidMaskWork A w factor).1.2 (8*factor)
  rw [← factorValue]
  unfold prepare
  change (if 0 < factor then _ else (none, (MeasuredCertifiedPaidFactor.prepare A w).2 + 4)).2 ≤ _
  split
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add classified scan) checked) 4
  · unfold budget
    omega

theorem prepare_sound {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) {mask : Adjacency n}
    (selected : (prepare A w).1 = some mask) :
    let cut := MeasuredCommonArcs.maskSupport mask
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  rw [prepare_refines] at selected
  exact CertifiedResidualHopGuard.tryMaskWithWork_sound A w fits selected

end DirectedFlowCutGap.AddressedPaidResidualHop
