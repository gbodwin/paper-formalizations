import DirectedFlowCutGap.CertifiedResidualClusterGuard
import DirectedFlowCutGap.AutomaticWeakLabels

/-! The optional residual-cluster shortcut can derive its own weak-component
labels. The existing label pass charges its Boolean weak closure separately. -/
namespace DirectedFlowCutGap.AutomaticCertifiedResidualCluster

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)

def residualFlags {n : ℕ} (A paid : Adjacency n) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => A[s.val][t.val] && !paid[s.val][t.val]

def grouping {n : ℕ} (A paid : Adjacency n) : Vector (Fin n) n × ℕ :=
  AutomaticWeakLabels.derive (residualFlags A paid)

theorem grouping_respects_arcs {n : ℕ} (A paid : Adjacency n) {s t : Fin n}
    (retained : A[s.val][t.val] = true ∧ paid[s.val][t.val] = false) :
    (grouping A paid).1[s.val] = (grouping A paid).1[t.val] := by
  apply AutomaticWeakLabels.adjacent
  change (residualFlags A paid)[s.val][t.val] = true
  simp only [residualFlags, Vector.getElem_ofFn, retained.1, retained.2, Bool.not_false, Bool.and_self]

theorem grouping_paid {n : ℕ} (A paid : Adjacency n) :
    (grouping A paid).2 ≤ AutomaticWeakLabels.budget n :=
  AutomaticWeakLabels.derive_paid (residualFlags A paid)

/-- Compute the binary paid flags once and reuse the same adjacency in the
automatic grouping and final local-degree check. -/
def tryCut {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  let paid := (RationalFactorTunedResidual.paidMaskWork A w factor).1.1
  let labels := (grouping A paid).1
  if 0 < factor ∧ CertifiedResidualClusterGuard.checkFlags A paid (fun v => labels[v.val]) (8*factor) = true then
    some (MeasuredCommonArcs.maskSupport paid)
  else none

theorem tryCut_sound {n : ℕ} (A : Adjacency n) (w : Weights n)
    {cut : Finset (Edge n)} (result : tryCut A w = some cut) :
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  let paid := (RationalFactorTunedResidual.paidMaskWork A w factor).1.1
  let labels := (grouping A paid).1
  exact CertifiedResidualClusterGuard.tryCutFlags_sound A w (fun v => labels[v.val]) result

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  match tryCut A w with
  | some cut => [cut]
  | none => CertifiedVertexHorizonEdgeFamily.cuts A w

theorem cuts_spec {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    0 < L.length ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let factor := (MeasuredCertifiedPaidFactor.prepare A w).1.1
  let paid := (RationalFactorTunedResidual.paidMaskWork A w factor).1.1
  let labels := (grouping A paid).1
  have same : tryCut A w = CertifiedResidualClusterGuard.tryCut A w (fun v => labels[v.val]) :=
    CertifiedResidualClusterGuard.tryCutFlags_refines A w _
  have family : cuts A w = CertifiedResidualClusterGuard.cuts A w (fun v => labels[v.val]) := by
    unfold cuts CertifiedResidualClusterGuard.cuts
    rw [same]
    cases CertifiedResidualClusterGuard.tryCut A w (fun v => labels[v.val]) <;> rfl
  rw [family]
  exact CertifiedResidualClusterGuard.cuts_spec A w (fun v => labels[v.val])

theorem cuts_singleton_of_accepted {n : ℕ} (A : Adjacency n) (w : Weights n) {cut : Finset (Edge n)}
    (accepted : tryCut A w = some cut) : (cuts A w).length = 1 := by
  simp [cuts, accepted]

end DirectedFlowCutGap.AutomaticCertifiedResidualCluster
