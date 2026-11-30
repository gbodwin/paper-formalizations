import DirectedFlowCutGap.AddressedReplicaPairedWires
import DirectedFlowCutGap.AddressedHeapRationalResidual

/-! The paired size round reads adjacency and both raw rational fields from
addressed state. The work polynomial uses the input field width. -/
namespace DirectedFlowCutGap.AddressedRationalPairedWires

open BinaryArithmetic (Bits)
open Polynomial
open AddressedVertexRounding (Runner)
open AddressedClosedPortLayoutRounding (runWithSurvivorPreparation)
open EncodedUnitCostReplication (Input)
open VertexReductionWidths (InputFits)
open RawNonnegativeRational (Code)
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open BinaryUniformChainControl (materializeClosed)
open AddressedCompactIntegerCutoff (runBinary)

private theorem finiteWidth {n : ℕ} (D : Input n) : ∃ b, InputFits D b := by
  obtain ⟨w,lengths⟩ := AddressedRationalFields.exists_fits D.weights
  obtain ⟨c,prices⟩ := AddressedRationalFields.exists_fits D.costs
  exact ⟨max w c,fun i => Code.bounded_mono (lengths i) (le_max_left _ _),
    fun i => Code.bounded_mono (prices i) (le_max_right _ _)⟩

def run : Runner := AddressedMeasuredReplicaRounding.runUsingResidual AddressedHeapRationalResidual.prepare

theorem run_charge {n b : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    (fits : InputFits D b) :
    ∃ fee ≤ MeasuredVertexReplicaPreparation.budget n+AddressedHeapRationalResidual.budget n b,
      run mode T D tape=
        ((runWithSurvivorPreparation mode T D tape).1,(runWithSurvivorPreparation mode T D tape).2+fee) :=
  PaidVertexRounding.runnerUsingMeasuredPreparation_charge_of_work MeasuredVertexReplicaPreparation.prepare
    BinaryPortPreparation.prepareAndReduceMeasuredSurvivors AddressedHeapRationalResidual.prepare
    (fun n => MeasuredVertexReplicaPreparation.budget n) (fun _ _ => MeasuredVertexReplicaPreparation.budget_mono)
    MeasuredVertexReplicaPreparation.prepare_charge materializeClosed runBinary mode T D tape _
    (AddressedHeapRationalResidual.prepare_charge D fits)

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  obtain ⟨_,width⟩ := finiteWidth D
  obtain ⟨_,_,same⟩ := run_charge mode T D tape width
  change (run mode T D tape).1.map PhysicalIntegerRounding.Result.observe=_
  rw [same]
  exact AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_observe mode T D tape

theorem run_accounted : Runner.Accounted run := by
  intro n mode T D tape out reached
  obtain ⟨_,width⟩ := finiteWidth D
  obtain ⟨fee,_,same⟩ := run_charge mode T D tape width
  change (run mode T D tape).1=some out at reached
  change out.paid ≤ (run mode T D tape).2
  rw [same] at reached ⊢
  exact (AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_accounted mode T D tape reached).trans
    (Nat.le_add_right _ fee)

theorem run_polynomial : Runner.PolynomialWork run := by
  obtain ⟨base,paid⟩ := AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_polynomial
  let widthCap : Polynomial ℕ := X+1+PhysicalSourceDispatch.instructionPolynomial
  refine ⟨base+(MeasuredVertexReplicaPreparation.budget X+AddressedHeapRationalResidual.budget X widthCap),?_⟩
  intro n b T y dimension trials width mode D fits tape
  obtain ⟨fee,work,same⟩ := run_charge mode T D tape fits
  change (run mode T D tape).2 ≤ _
  simp only [same,eval_add,MeasuredVertexReplicaPreparation.budget_eval,AddressedHeapRationalResidual.budget_eval,
    widthCap,eval_X,eval_one]
  exact Nat.add_le_add (paid dimension trials width mode D fits tape)
    (work.trans (Nat.add_le_add (MeasuredVertexReplicaPreparation.budget_mono dimension)
      (AddressedHeapRationalResidual.budget_mono dimension width)))

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput := AddressedReplicaPairedWires.vertexUsing run κ source tape
def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput := AddressedReplicaPairedWires.edgeUsing run κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedReplicaPairedWires.vertexWithAddressedHeavy κ source tape).1 :=
  (AddressedReplicaPairedWires.vertexUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    ((AddressedReplicaPairedWires.vertexWithAddressedHeavy_value κ source tape).trans
      (AddressedReplicaPairedWires.vertex_value κ source tape)).symm

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedReplicaPairedWires.edgeWithAddressedHeavy κ source tape).1 :=
  (AddressedReplicaPairedWires.edgeUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    ((AddressedReplicaPairedWires.edgeWithAddressedHeavy_value κ source tape).trans
      (AddressedReplicaPairedWires.edge_value κ source tape)).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.vertexUsing_polynomial run run_observe run_accounted run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.edgeUsing_polynomial run run_observe run_accounted run_polynomial

end DirectedFlowCutGap.AddressedRationalPairedWires
