import DirectedFlowCutGap.AddressedResidualDefaultSampler
import DirectedFlowCutGap.MeasuredOriginalDemandPaidSingleton

/-! Measure both reached singleton checks of the default-capable sampler. -/
namespace DirectedFlowCutGap.MeasuredResidualDefaultSetup

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open MeasuredCommonArcs (maskSupport)

def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Adjacency n) × ℕ :=
  let first := AddressedPaidResidualHop.prepare A w
  match first.1 with
  | some paid => (some paid,first.2)
  | none =>
    let next := MeasuredOriginalDemandPaidSingleton.prepareCertified A w
    (next.1,first.2 + next.2)

theorem prepare_value {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (prepare A w).1.map maskSupport = AddressedResidualDefaultSampler.shortcut A w := by
  cases reached : (AddressedPaidResidualHop.prepare A w).1 with
  | none =>
    simpa only [prepare, reached, AddressedResidualDefaultSampler.shortcut] using
      MeasuredOriginalDemandPaidSingleton.prepareCertified_value A w fit
  | some paid => simp only [prepare, reached, AddressedResidualDefaultSampler.shortcut, Option.map_some]

def budget (n width limit : ℕ) : ℕ :=
  AddressedPaidResidualHop.budget n width limit +
    (MeasuredCertifiedPaidFactor.budget n width + MeasuredOriginalDemandPaidSingleton.budget n width)

theorem prepare_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (prepare A w).2 ≤ budget n width (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) := by
  have first := AddressedPaidResidualHop.prepare_paid A w positive fit
  cases reached : (AddressedPaidResidualHop.prepare A w).1 with
  | none =>
    simp only [prepare, reached, budget]
    exact Nat.add_le_add first (MeasuredOriginalDemandPaidSingleton.prepareCertified_paid A w positive fit)
  | some paid =>
    simp only [prepare, reached, budget]
    exact first.trans (Nat.le_add_right _ _)

end DirectedFlowCutGap.MeasuredResidualDefaultSetup
