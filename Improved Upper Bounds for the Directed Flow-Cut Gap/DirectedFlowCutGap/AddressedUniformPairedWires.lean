import DirectedFlowCutGap.AddressedUniformChain
import DirectedFlowCutGap.AddressedPortLayoutPairedWires

/-! Both paired solvers read the uniform-chain adjacency from addressed
storage, with identical cut observations and an explicit preparation cap. -/
namespace DirectedFlowCutGap.AddressedUniformPairedWires

open BinaryArithmetic (Bits)
open Polynomial
open AddressedVertexRounding (Runner)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open PhysicalCoverAccess (Read)
open EncodedUnitCostReplication (Input)
open EncodedHeavyVertexPreparation (build_size_le)
open AddressedCompactIntegerCutoff (runBinary)
open AddressedHeapRationalResidual (prepare_charge)

def run : Runner := PaidVertexRounding.runnerUsingMeasuredPreparation AddressedPortLayoutPairedWires.prepare
  AddressedHeapRationalResidual.prepare AddressedUniformChain.materialize runBinary

theorem run_refines {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : Bits) :
    let prior := AddressedPortLayoutPairedWires.run mode T D tape
    let next := run mode T D tape
    next.1.map PhysicalIntegerRounding.Result.observe=prior.1.map PhysicalIntegerRounding.Result.observe ∧
      next.2 ≤ prior.2+AddressedUniformChain.budget (6*(4*n^2)) := by
  obtain ⟨_,fits⟩ := AddressedRationalPairedWires.finiteWidth D
  obtain ⟨_,_,same⟩ := prepare_charge D fits
  have size : (AddressedHeapRationalResidual.prepare D).1.1.1.size ≤ n := by
    rw [same]
    exact (BinaryHeavyPreparation.prepare_value D).symm ▸ build_size_le D (EncodedCubeRootThreshold.threshold n)
  exact PaidVertexRounding.runnerUsingMeasuredPreparation_builder_refines AddressedPortLayoutPairedWires.prepare
    AddressedHeapRationalResidual.prepare AddressedPortLayoutPairedWires.prepare_refines
    AddressedUniformChain.materialize BinaryUniformChainControl.materializeClosed
    (fun B => AddressedUniformChain.budget B) AddressedUniformChain.materialize_value
    BinaryUniformChainControl.materializeClosed_value AddressedUniformChain.materialize_paid
    (fun _ _ => AddressedUniformChain.budget_mono) runBinary mode T D tape size

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  exact (run_refines mode T D tape).1.trans (AddressedPortLayoutPairedWires.run_observe mode T D tape)

theorem run_accounted : Runner.Accounted run := by
  intro n mode T D tape out reached
  exact PaidVertexRounding.runnerUsingMeasuredPreparation_result_paid AddressedPortLayoutPairedWires.prepare
    AddressedHeapRationalResidual.prepare AddressedUniformChain.materialize (fun B => AddressedUniformChain.budget B)
    AddressedUniformChain.materialize_value AddressedUniformChain.materialize_paid runBinary
    (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)
    mode T D tape out reached

theorem run_polynomial : Runner.PolynomialWork run := by
  obtain ⟨base,paid⟩ := AddressedPortLayoutPairedWires.run_polynomial
  refine ⟨base+AddressedUniformChain.budget (6*(4*X^2)),?_⟩
  intro n b T y dimension trials width mode D fits tape
  have grow : 6*(4*n^2) ≤ 6*(4*y^2) := by gcongr
  change (run mode T D tape).2 ≤ _
  simp only [eval_add,AddressedUniformChain.budget_eval,eval_mul,eval_pow,eval_X,eval_ofNat]
  exact (run_refines mode T D tape).2.trans
    (Nat.add_le_add (paid dimension trials width mode D fits tape) (AddressedUniformChain.budget_mono grow))

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput := AddressedReplicaPairedWires.vertexUsing run κ source tape
def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput := AddressedReplicaPairedWires.edgeUsing run κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedPortLayoutPairedWires.vertex κ source tape).1 :=
  (AddressedReplicaPairedWires.vertexUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.vertexUsing_value AddressedPortLayoutPairedWires.run
      AddressedPortLayoutPairedWires.run_observe AddressedPortLayoutPairedWires.run_accounted
      AddressedPortLayoutPairedWires.run_polynomial κ source tape).symm

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedPortLayoutPairedWires.edge κ source tape).1 :=
  (AddressedReplicaPairedWires.edgeUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.edgeUsing_value AddressedPortLayoutPairedWires.run
      AddressedPortLayoutPairedWires.run_observe AddressedPortLayoutPairedWires.run_accounted
      AddressedPortLayoutPairedWires.run_polynomial κ source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.vertexUsing_polynomial run run_observe run_accounted run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.edgeUsing_polynomial run run_observe run_accounted run_polynomial

end DirectedFlowCutGap.AddressedUniformPairedWires
