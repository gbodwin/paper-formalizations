import DirectedFlowCutGap.AddressedRefutationPrices
import DirectedFlowCutGap.BinaryEdgeProjection

/-! Read original rational lengths from one reusable pair of addressed
tables. Both the distance routines and per-edge consumers see unreduced fractions. -/
namespace DirectedFlowCutGap.AddressedCertificateWeights

open BinaryArithmetic (Bits)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open AddressedRefutationPrices (Prepared prepBudget lookupBudget observe)

private def flatten {n : Nat} (w : Weights n) : Vector BinaryRational.Fraction (n*n) :=
  Vector.ofFn fun i =>
    let e := (finProdFinEquiv : Edge n ≃ Fin (n*n)).symm i
    w[e.1.val][e.2.val]

def prepare {n : Nat} (w : Weights n) (source : Bits) : Prepared :=
  AddressedRefutationPrices.prepare (flatten w) source

theorem prepare_flat {n : Nat} (w : Weights n) (source : Bits) :
    prepare w source = AddressedRefutationPrices.prepare (n := n) w.flatten source := by
  unfold prepare
  congr 1
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_flatten]
  simp only [flatten,Vector.getElem_ofFn]
  rfl

private theorem flatten_fits {n width : Nat} (w : Weights n)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) (i : Fin (n*n)) :
    StoredBounded (flatten w)[i.val] width := by
  simpa only [flatten,Vector.getElem_ofFn,Fin.eta] using
    fits (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem prepare_paid {n width : Nat} (w : Weights n) (source : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (prepare w source).operations ≤ prepBudget n width :=
  AddressedRefutationPrices.prepare_paid _ _ (flatten_fits w fits)

theorem observe_spec {n width : Nat} (w : Weights n) (source : Bits) (e : Edge n)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (observe (prepare w source) e).1 = w[e.1.val][e.2.val] ∧
    (observe (prepare w source) e).2 ≤ lookupBudget n width := by
  simpa only [prepare,flatten,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply] using
    AddressedRefutationPrices.observe_spec (flatten w) source e (flatten_fits w fits)

/-- Reconstruct the typed matrix through physical reads. Per-edge callers
can independently reuse the original table handles. -/
def materialize {n : Nat} (ready : Prepared) : Weights n × Nat :=
  BinaryEdgeProjection.matrix fun i =>
    observe ready ((finProdFinEquiv : Edge n ≃ Fin (n*n)).symm i)

set_option maxHeartbeats 800000 in
theorem materialize_spec {n width : Nat} (w : Weights n) (source : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (materialize (prepare w source)).1 = w ∧
    (materialize (n := n) (prepare w source)).2 ≤ BinaryEdgeProjection.readbackBudget n (lookupBudget n width) := by
  constructor
  · rw [materialize,BinaryEdgeProjection.matrix_value]
    apply Vector.ext
    intro s hs
    apply Vector.ext
    intro t ht
    simp only [Vector.getElem_ofFn]
    rw [Equiv.symm_apply_apply]
    exact (observe_spec w source (⟨s,hs⟩,⟨t,ht⟩) fits).1
  · exact BinaryEdgeProjection.matrix_paid _ (fun i =>
      (observe_spec w source (finProdFinEquiv.symm i) fits).2)

def budget {R : Type*} [Semiring R] (n width : R) : R :=
  let cell := lookupBudget n width
  let accesses := n*n*cell
  prepBudget n width + BinaryEdgeProjection.readbackBudget n cell + accesses + accesses + 4

theorem budget_eval (n width : Polynomial Nat) (span : Nat) :
    (budget n width).eval span = budget (n.eval span) (width.eval span) := by
  simp [budget,prepBudget,lookupBudget,PhysicalCertificateMaskReads.wordCachePrepBudget,
    PhysicalCertificateMaskReads.wordCacheLookupBudget,
    PhysicalCertificateMaskReads.checkedEdgeIndexCost_eval,PhysicalCertificateMaskReads.cacheCost,
    AddressedVectorSetup.heapBudget,AddressedVectorSetup.packBudget,AddressedVectorRead.keyBudget,
    AddressedVectorRead.budget_eval,BinaryEdgeProjection.readbackBudget]

theorem budget_mono {n cap width limit : Nat}
    (dims : n ≤ cap) (bits : width ≤ limit) : budget n width ≤ budget cap limit := by
  have index := PhysicalCertificateMaskReads.checkedEdgeIndexCost_mono dims
  unfold budget prepBudget lookupBudget BinaryEdgeProjection.readbackBudget
    PhysicalCertificateMaskReads.wordCachePrepBudget PhysicalCertificateMaskReads.wordCacheLookupBudget
    PhysicalCertificateMaskReads.cacheCost AddressedVectorSetup.heapBudget AddressedVectorSetup.packBudget
    AddressedVectorRead.keyBudget AddressedVectorRead.budget
  dsimp only [AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]
  gcongr

end DirectedFlowCutGap.AddressedCertificateWeights
