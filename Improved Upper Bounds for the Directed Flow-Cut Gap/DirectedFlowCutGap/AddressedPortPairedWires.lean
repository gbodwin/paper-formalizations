import DirectedFlowCutGap.AddressedRationalPairedWires

/-! Both paired strategies read the surviving closed-port adjacency from
addressed storage before the cost replica is assembled. -/
namespace DirectedFlowCutGap.AddressedPortPairedWires

open BinaryArithmetic (Bits)
open Polynomial
open EncodedUnitCostReplication (Input)
open VertexReductionWidths (InputFits)
open AddressedVertexRounding (Runner)
open AddressedClosedPortLayoutRounding (runFinal)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedHeapReplicaPreparation (prepareWithPortReads budgetWithPortReads)
open BinaryUniformChainControl (materializeClosed)
open AddressedCompactIntegerCutoff (runBinary)
open PhysicalCoverAccess (Read)
open PaidVertexRounding (closedLayoutPreparation runnerUsingMeasuredPreparation_closedLayout)

def run : Runner := AddressedRationalPairedWires.runUsing prepareWithPortReads

theorem run_charge {n b : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : Bits) (fits : InputFits D b) :
    ∃ fee ≤ budgetWithPortReads n+AddressedHeapRationalResidual.budget n b,
      run mode T D tape=((runFinal mode T D tape).1,(runFinal mode T D tape).2+fee) := by
  have prepared {m : ℕ} (P : Input m) : ∃ fee ≤ budgetWithPortReads m,
      prepareWithPortReads P=((closedLayoutPreparation P).1,(closedLayoutPreparation P).2+fee) := by
    simpa only [closedLayoutPreparation,Nat.zero_add] using AddressedHeapReplicaPreparation.prepareWithPortReads_charge P
  simpa only [run,AddressedRationalPairedWires.runUsing,runFinal,runnerUsingMeasuredPreparation_closedLayout] using
    PaidVertexRounding.runnerUsingMeasuredPreparation_charge_of_work prepareWithPortReads closedLayoutPreparation
      AddressedHeapRationalResidual.prepare (fun m => budgetWithPortReads m)
      (fun _ _ => AddressedHeapReplicaPreparation.budgetWithPortReads_mono)
      prepared materializeClosed runBinary mode T D tape
      (AddressedHeapRationalResidual.budget n b) (AddressedHeapRationalResidual.prepare_charge D fits)

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  obtain ⟨_,width⟩ := AddressedRationalPairedWires.finiteWidth D
  obtain ⟨_,_,same⟩ := run_charge mode T D tape width
  change (run mode T D tape).1.map PhysicalIntegerRounding.Result.observe=_
  rw [same]
  exact AddressedClosedPortLayoutRounding.runFinal_observe mode T D tape

theorem run_accounted : Runner.Accounted run := by
  intro n mode T D tape out reached
  obtain ⟨_,width⟩ := AddressedRationalPairedWires.finiteWidth D
  obtain ⟨fee,_,same⟩ := run_charge mode T D tape width
  change (run mode T D tape).1=some out at reached
  change out.paid ≤ (run mode T D tape).2
  rw [same] at reached ⊢
  exact (AddressedClosedPortLayoutRounding.runFinal_result_paid mode T D tape reached).trans
    (Nat.le_add_right _ fee)

theorem run_polynomial : Runner.PolynomialWork run := by
  obtain ⟨base,paid⟩ := AddressedClosedPortLayoutRounding.runFinal_polynomial_bound
  let widthCap : Polynomial ℕ := X+1+PhysicalSourceDispatch.instructionPolynomial
  refine ⟨base+(budgetWithPortReads X+AddressedHeapRationalResidual.budget X widthCap),?_⟩
  intro n b T y dimension trials width mode D fits tape
  obtain ⟨fee,work,same⟩ := run_charge mode T D tape fits
  change (run mode T D tape).2 ≤ _
  simp only [same,eval_add,AddressedHeapReplicaPreparation.budgetWithPortReads_eval,
    AddressedHeapRationalResidual.budget_eval,widthCap,eval_X,eval_one]
  exact Nat.add_le_add (paid dimension trials width mode D fits tape)
    (work.trans (Nat.add_le_add (AddressedHeapReplicaPreparation.budgetWithPortReads_mono dimension)
      (AddressedHeapRationalResidual.budget_mono dimension width)))

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput := AddressedReplicaPairedWires.vertexUsing run κ source tape
def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput := AddressedReplicaPairedWires.edgeUsing run κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedRationalPairedWires.vertexWithAddressedReplica κ source tape).1 := by
  refine (AddressedReplicaPairedWires.vertexUsing_value run run_observe run_accounted run_polynomial κ source tape).trans ?_
  exact (AddressedReplicaPairedWires.vertexUsing_value AddressedRationalPairedWires.runWithAddressedReplica
    AddressedRationalPairedWires.runWithAddressedReplica_observe AddressedRationalPairedWires.runWithAddressedReplica_accounted
    AddressedRationalPairedWires.runWithAddressedReplica_polynomial κ source tape).symm

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedRationalPairedWires.edgeWithAddressedReplica κ source tape).1 := by
  refine (AddressedReplicaPairedWires.edgeUsing_value run run_observe run_accounted run_polynomial κ source tape).trans ?_
  exact (AddressedReplicaPairedWires.edgeUsing_value AddressedRationalPairedWires.runWithAddressedReplica
    AddressedRationalPairedWires.runWithAddressedReplica_observe AddressedRationalPairedWires.runWithAddressedReplica_accounted
    AddressedRationalPairedWires.runWithAddressedReplica_polynomial κ source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.vertexUsing_polynomial run run_observe run_accounted run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.edgeUsing_polynomial run run_observe run_accounted run_polynomial

end DirectedFlowCutGap.AddressedPortPairedWires
