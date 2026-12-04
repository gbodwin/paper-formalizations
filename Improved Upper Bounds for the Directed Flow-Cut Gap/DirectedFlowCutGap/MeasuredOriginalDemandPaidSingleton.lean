import DirectedFlowCutGap.OriginalDemandPaidSingleton
import DirectedFlowCutGap.RationalClippedThresholdDistance
import DirectedFlowCutGap.MeasuredDirectDemandClosure

/-! Measure the checked paid singleton on actual original threshold demands. -/
namespace DirectedFlowCutGap.MeasuredOriginalDemandPaidSingleton

open scoped NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalFactorTunedResidual (paidEdges paidMaskWork paidMaskWorkBudget paidMaskWork_spec)
open RationalClippedThresholdDistance (rows prepareRows demandsPrepared)
open MeasuredDirectDemandClosure (packedChecks packedChecksBudget)
open MeasuredCommonArcs (maskSupport)
open ExactFlowCutGap (efg)

def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) : Option (Adjacency n) × ℕ :=
  let table := prepareRows A w
  let pairs := demandsPrepared table.1
  let paid := paidMaskWork A w factor
  let checked := packedChecks A pairs.1 paid.1.1
  (if checked.1 then some paid.1.1 else none, table.2 + pairs.2 + paid.2 + checked.2 + 4)

private theorem flags_as_mask {n : ℕ} (flags : Adjacency n) :
    DirectDemandWire.mask (maskSupport flags) = flags := by
  ext s t
  simp [DirectDemandWire.mask]

private theorem demands_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (demandsPrepared (prepareRows A w).1).1 = demands A w :=
  (RationalClippedThresholdDistance.demandsPrepared_value (rows A w)).trans
    (RationalClippedThresholdDistance.thresholdDemands_eq A w)

theorem prepare_value {n factor width : ℕ} (A : Adjacency n) (w : Weights n) (factorFits : factor ≤ n)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (prepare A w factor).1.map maskSupport = OriginalDemandPaidSingleton.select A w factor := by
  let flags := (paidMaskWork A w factor).1.1
  have support : maskSupport flags = paidEdges A w factor := (paidMaskWork_spec A w factorFits fit).1
  have actual : paidEdges A w factor ⊆ graphEdges (BinaryFractionalWalkOracle.graph A) := by
    rw [← RationalExactEdgeOracle.arcSet_value]
    exact Finset.filter_subset _ _
  have checked : (packedChecks A (demands A w) flags).1 = true ↔ Good A w (paidEdges A w factor) := by
    rw [MeasuredDirectDemandClosure.packedChecks_value, ← flags_as_mask flags,
      MeasuredDirectDemandClosure.checks_value, support]
    exact ⟨fun cut => ⟨actual, cut⟩, fun good => good.2⟩
  have same : (packedChecks A (demands A w) flags).1 =
      RationalExactEdgeOracle.checkDemandCut A (demands A w) (paidEdges A w factor) :=
    Bool.eq_iff_iff.mpr (checked.trans (RationalExactEdgeOracle.checkDemandCut_original_iff A w _).symm)
  simp only [prepare, OriginalDemandPaidSingleton.select, demands_value, ← same]
  split
  · exact congrArg some support
  · rfl

def budget (n width : ℕ) : ℕ :=
  (n * CachedDistanceTable.columnWork n width + n + 1) +
    (n*n * (2048 * (n*(width+2)+2)^2 + 7) + 1) +
    paidMaskWorkBudget n width + packedChecksBudget n (n*n) + 4

theorem prepare_paid {n factor width : ℕ} (A : Adjacency n) (w : Weights n) (factorFits : factor ≤ n)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (prepare A w factor).2 ≤ budget n width := by
  have table := RationalClippedThresholdDistance.prepareRows_paid A w fit
  have pairs := RationalClippedThresholdDistance.demandsPrepared_paid (rows A w)
    (show 1 ≤ n*(width+2)+1 by omega) (RationalClippedThresholdDistance.preparedRows_width A w fit)
  have paid := (paidMaskWork_spec A w factorFits fit).2.2
  have closure := (MeasuredDirectDemandClosure.packedChecks_paid A (demandsPrepared (rows A w)).1
    (paidMaskWork A w factor).1.1).trans (MeasuredDirectDemandClosure.packedChecksBudget_mono le_rfl
    (RationalClippedThresholdDistance.demandsPrepared_length_le (rows A w)))
  have joined := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add table pairs) paid) closure) 4
  simpa only [prepare, budget, rows, Nat.add_assoc] using joined

def prepareCertified {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Adjacency n) × ℕ :=
  let classified := MeasuredCertifiedPaidFactor.prepare A w
  let result := prepare A w classified.1.1
  (result.1, classified.2 + result.2)

private theorem certifiedFactor_fits {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (MeasuredCertifiedPaidFactor.prepare A w).1.1 ≤ n := by
  rw [MeasuredCertifiedPaidFactor.prepare_value]
  exact (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
    ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))

theorem prepareCertified_value {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (prepareCertified A w).1.map maskSupport = OriginalDemandPaidSingleton.selectCertified A w :=
  prepare_value A w (certifiedFactor_fits A w) fit

theorem prepareCertified_sound {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) {paid : Adjacency n}
    (selected : (prepareCertified A w).1 = some paid) :
    Good A w (maskSupport paid) ∧ ∀ e ∈ maskSupport paid, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have refined := (prepareCertified_value A w fit).symm
  rw [selected, Option.map_some] at refined
  exact OriginalDemandPaidSingleton.selectCertified_sound refined

theorem prepareCertified_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (prepareCertified A w).2 ≤ MeasuredCertifiedPaidFactor.budget n width + budget n width :=
  Nat.add_le_add (MeasuredCertifiedPaidFactor.prepare_paid A w positive fit)
    (prepare_paid A w (certifiedFactor_fits A w) fit)

end DirectedFlowCutGap.MeasuredOriginalDemandPaidSingleton
