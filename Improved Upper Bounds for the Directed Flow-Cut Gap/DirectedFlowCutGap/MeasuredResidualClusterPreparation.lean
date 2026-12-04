import DirectedFlowCutGap.AutomaticCertifiedResidualCluster

/-! Record binary factor selection, paid flags and automatic grouping. The
final degree/label certificate and selected cut materialization are outside
this preparation fee. -/
namespace DirectedFlowCutGap.MeasuredResidualClusterPreparation

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open AutomaticCertifiedResidualCluster (residualFlags grouping)

private def rowWork {n : ℕ} (A paid : Adjacency n) (s : Fin n) : Vector Bool n × ℕ :=
  let original := EncodedArrayStorage.readCallback A s
  let removed := EncodedArrayStorage.readCallback paid s
  let row := EncodedRoundingInput.tabulate fun t : Fin n =>
    let arc := EncodedArrayStorage.readCallback original.1 t
    let flag := EncodedArrayStorage.readCallback removed.1 t
    (arc.1 && !flag.1, arc.2 + flag.2 + 2)
  (row.1, original.2 + removed.2 + row.2)

def residualWork {n : ℕ} (A paid : Adjacency n) : Adjacency n × ℕ :=
  EncodedRoundingInput.tabulate (rowWork A paid)

def residualBudget (n : ℕ) : ℕ :=
  n*(14 + (n*16 + EncodedRoundingInput.arrayBound n)) + EncodedRoundingInput.arrayBound n

theorem residualWork_value {n : ℕ} (A paid : Adjacency n) :
    (residualWork A paid).1 = residualFlags A paid := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [residualWork, residualFlags, EncodedRoundingInput.tabulate_value, rowWork,
    EncodedArrayStorage.readCallback, Vector.getElem_ofFn]

theorem residualWork_paid {n : ℕ} (A paid : Adjacency n) :
    (residualWork A paid).2 ≤ residualBudget n := by
  apply EncodedRoundingInput.tabulate_bound
  intro i
  unfold rowWork EncodedArrayStorage.readCallback
  dsimp only
  apply Nat.add_le_add_left
  exact EncodedRoundingInput.tabulate_bound _ 16 (fun _ => le_rfl)

def groupingWork {n : ℕ} (A paid : Adjacency n) : Vector (Fin n) n × ℕ :=
  let residual := residualWork A paid
  let labels := AutomaticWeakLabels.derive residual.1
  (labels.1, residual.2 + labels.2)

theorem groupingWork_value {n : ℕ} (A paid : Adjacency n) :
    (groupingWork A paid).1 = (grouping A paid).1 := by
  simp only [groupingWork, grouping, residualWork_value]

theorem groupingWork_paid {n : ℕ} (A paid : Adjacency n) :
    (groupingWork A paid).2 ≤ residualBudget n + AutomaticWeakLabels.budget n :=
  Nat.add_le_add (residualWork_paid A paid) (AutomaticWeakLabels.derive_paid _)

/-- The returned fee accounts for preparation up to the certificate. -/
def tryCutWithSetup {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) × ℕ :=
  let prepared := MeasuredCertifiedPaidFactor.prepare A w
  let factor := prepared.1.1
  let scanned := RationalFactorTunedResidual.paidMaskWork A w factor
  let paid := scanned.1.1
  let labels := groupingWork A paid
  let accepted := 0 < factor ∧ CertifiedResidualClusterGuard.checkFlags A paid
    (fun v => labels.1[v.val]) (8*factor) = true
  (if accepted then some (MeasuredCommonArcs.maskSupport paid) else none,
    prepared.2 + scanned.2 + labels.2)

def setupBudget (n width : ℕ) : ℕ :=
  MeasuredCertifiedPaidFactor.budget n width + RationalFactorTunedResidual.paidMaskWorkBudget n width +
    (residualBudget n + AutomaticWeakLabels.budget n)

theorem tryCutWithSetup_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (tryCutWithSetup A w).1 = AutomaticCertifiedResidualCluster.tryCut A w := by
  simp only [tryCutWithSetup, AutomaticCertifiedResidualCluster.tryCut, groupingWork_value]

theorem tryCutWithSetup_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (tryCutWithSetup A w).2 ≤ setupBudget n width := by
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  have factorBound : factor ≤ n := by
    simp only [factor, MeasuredCertifiedPaidFactor.prepare_value]
    exact (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
      ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))
  have scan := (RationalFactorTunedResidual.paidMaskWork_spec A w factorBound fits).2.2
  exact Nat.add_le_add (Nat.add_le_add (MeasuredCertifiedPaidFactor.prepare_paid A w positive fits) scan)
    (groupingWork_paid A _)

end DirectedFlowCutGap.MeasuredResidualClusterPreparation
