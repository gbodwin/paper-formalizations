import DirectedFlowCutGap.AddressedUniformPairedWires

/-! Both paired original inputs use the addressed core and whole-fiber
pullbacks of the weighted reduction. The returned optional cut, suffix
and reference fees agree, with bounded additional recorded work. -/
namespace DirectedFlowCutGap.AddressedWeightedProjectionWires

open BinaryArithmetic (Bits)
open Polynomial
open AddressedVertexRounding (Runner)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open PhysicalCoverAccess (Read)
open EncodedUnitCostReplication (Input)

private theorem preparedDimensions :
    PaidVertexRounding.PreparationDimensions AddressedPortLayoutPairedWires.prepare :=
  PaidVertexRounding.preparationDimensions_of_accounting AddressedPortLayoutPairedWires.prepare_refines

private theorem residualDimensions {n : ℕ} (D : Input n) :
    (AddressedHeapRationalResidual.prepare D).1.1.1.size ≤ n := by
  obtain ⟨_,fits⟩ := AddressedRationalPairedWires.finiteWidth D
  obtain ⟨_,_,same⟩ := AddressedHeapRationalResidual.prepare_charge D fits
  rw [same]
  exact (BinaryHeavyPreparation.prepare_value D).symm ▸
    EncodedHeavyVertexPreparation.build_size_le D (EncodedCubeRootThreshold.threshold n)

def run : Runner := PaidVertexRounding.runnerUsingAddressedWeightedPullbacks
  AddressedPortLayoutPairedWires.prepare AddressedHeapRationalResidual.prepare
  AddressedUniformChain.materialize AddressedCompactIntegerCutoff.runBinary

theorem run_refines {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let prior := AddressedUniformPairedWires.run mode T D tape
    let next := run mode T D tape
    next.1=prior.1 ∧ next.2≤prior.2+AddressedProjectionPullbacks.weightedBudget n :=
  PaidVertexRounding.runnerUsingAddressedWeightedPullbacks_refines AddressedPortLayoutPairedWires.prepare
    preparedDimensions AddressedHeapRationalResidual.prepare (fun D => residualDimensions D)
    AddressedUniformChain.materialize AddressedCompactIntegerCutoff.runBinary mode T D tape

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  exact (congrArg (Option.map PhysicalIntegerRounding.Result.observe) (run_refines mode T D tape).1).trans
    (AddressedUniformPairedWires.run_observe mode T D tape)

theorem run_accounted : Runner.Accounted run := by
  intro n mode T D tape out reached
  exact PaidVertexRounding.runnerUsingAddressedWeightedPullbacks_result_paid AddressedPortLayoutPairedWires.prepare
    AddressedHeapRationalResidual.prepare AddressedUniformChain.materialize (fun B => AddressedUniformChain.budget B)
    AddressedUniformChain.materialize_value AddressedUniformChain.materialize_paid AddressedCompactIntegerCutoff.runBinary
    (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)
    mode T D tape out reached

theorem run_polynomial : Runner.PolynomialWork run := by
  obtain ⟨base,paid⟩ := AddressedUniformPairedWires.run_polynomial
  refine ⟨base+AddressedProjectionPullbacks.weightedBudget X,?_⟩
  intro n b T y dimension trials width mode D fits tape
  change (run mode T D tape).2 ≤ _
  simp only [eval_add,AddressedProjectionPullbacks.weightedBudget_eval,eval_X]
  exact (run_refines mode T D tape).2.trans (Nat.add_le_add (paid dimension trials width mode D fits tape)
    (AddressedProjectionPullbacks.weightedBudget_mono dimension))

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput := AddressedReplicaPairedWires.vertexUsing run κ source tape
def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput := AddressedReplicaPairedWires.edgeUsing run κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedUniformPairedWires.vertex κ source tape).1 :=
  (AddressedReplicaPairedWires.vertexUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.vertexUsing_value AddressedUniformPairedWires.run
      AddressedUniformPairedWires.run_observe AddressedUniformPairedWires.run_accounted
      AddressedUniformPairedWires.run_polynomial κ source tape).symm

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedUniformPairedWires.edge κ source tape).1 :=
  (AddressedReplicaPairedWires.edgeUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.edgeUsing_value AddressedUniformPairedWires.run
      AddressedUniformPairedWires.run_observe AddressedUniformPairedWires.run_accounted
      AddressedUniformPairedWires.run_polynomial κ source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.vertexUsing_polynomial run run_observe run_accounted run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.edgeUsing_polynomial run run_observe run_accounted run_polynomial

end DirectedFlowCutGap.AddressedWeightedProjectionWires
