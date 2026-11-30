import DirectedFlowCutGap.AddressedHeapReplicaPreparation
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
open PaidVertexRounding (MeasuredPreparation)

private theorem finiteWidth {n : ℕ} (D : Input n) : ∃ b, InputFits D b := by
  obtain ⟨w,lengths⟩ := AddressedRationalFields.exists_fits D.weights
  obtain ⟨c,prices⟩ := AddressedRationalFields.exists_fits D.costs
  exact ⟨max w c,fun i => Code.bounded_mono (lengths i) (le_max_left _ _),
    fun i => Code.bounded_mono (prices i) (le_max_right _ _)⟩

def PreparationCharge (prepare : MeasuredPreparation) (bound : ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} (D : Input n), ∃ fee ≤ bound n,
    prepare D=((BinaryPortPreparation.prepareAndReduceMeasuredSurvivors D).1,
      (BinaryPortPreparation.prepareAndReduceMeasuredSurvivors D).2+fee)

def runUsing (prepare : MeasuredPreparation) : Runner :=
  PaidVertexRounding.runnerUsingMeasuredPreparation prepare AddressedHeapRationalResidual.prepare materializeClosed runBinary

theorem runUsing_charge (prepare : MeasuredPreparation) (bound : ℕ → ℕ) (mono : Monotone bound)
    (weighted : PreparationCharge prepare bound) {n b : ℕ} (mode : ChargedVertexModes.Mode)
    (T : ℕ) (D : Input n) (tape : Bits) (fits : InputFits D b) :
    ∃ fee ≤ bound n+AddressedHeapRationalResidual.budget n b,
      runUsing prepare mode T D tape=
        ((runWithSurvivorPreparation mode T D tape).1,(runWithSurvivorPreparation mode T D tape).2+fee) :=
  PaidVertexRounding.runnerUsingMeasuredPreparation_charge_of_work prepare
    BinaryPortPreparation.prepareAndReduceMeasuredSurvivors AddressedHeapRationalResidual.prepare
    bound mono weighted materializeClosed runBinary mode T D tape _
    (AddressedHeapRationalResidual.prepare_charge D fits)

theorem runUsing_observe (prepare : MeasuredPreparation) (bound : ℕ → ℕ) (mono : Monotone bound)
    (weighted : PreparationCharge prepare bound) : Runner.Sound (runUsing prepare) := by
  intro n mode T D tape
  obtain ⟨_,width⟩ := finiteWidth D
  obtain ⟨_,_,same⟩ := runUsing_charge prepare bound mono weighted mode T D tape width
  change (runUsing prepare mode T D tape).1.map PhysicalIntegerRounding.Result.observe=_
  rw [same]
  exact AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_observe mode T D tape

theorem runUsing_accounted (prepare : MeasuredPreparation) (bound : ℕ → ℕ) (mono : Monotone bound)
    (weighted : PreparationCharge prepare bound) : Runner.Accounted (runUsing prepare) := by
  intro n mode T D tape out reached
  obtain ⟨_,width⟩ := finiteWidth D
  obtain ⟨fee,_,same⟩ := runUsing_charge prepare bound mono weighted mode T D tape width
  change (runUsing prepare mode T D tape).1=some out at reached
  change out.paid ≤ (runUsing prepare mode T D tape).2
  rw [same] at reached ⊢
  exact (AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_accounted mode T D tape reached).trans
    (Nat.le_add_right _ fee)

theorem runUsing_polynomial (prepare : MeasuredPreparation) (bound : ℕ → ℕ) (mono : Monotone bound)
    (weighted : PreparationCharge prepare bound) (cost : Polynomial ℕ)
    (costFit : ∀ {n y : ℕ}, n ≤ y → bound n ≤ cost.eval y) : Runner.PolynomialWork (runUsing prepare) := by
  obtain ⟨base,paid⟩ := AddressedClosedPortLayoutRounding.runWithSurvivorPreparation_polynomial
  let widthCap : Polynomial ℕ := X+1+PhysicalSourceDispatch.instructionPolynomial
  refine ⟨base+(cost+AddressedHeapRationalResidual.budget X widthCap),?_⟩
  intro n b T y dimension trials width mode D fits tape
  obtain ⟨fee,work,same⟩ := runUsing_charge prepare bound mono weighted mode T D tape fits
  change (runUsing prepare mode T D tape).2 ≤ _
  simp only [same,eval_add,AddressedHeapRationalResidual.budget_eval,widthCap,eval_X,eval_one]
  exact Nat.add_le_add (paid dimension trials width mode D fits tape)
    (work.trans (Nat.add_le_add (costFit dimension) (AddressedHeapRationalResidual.budget_mono dimension width)))

private theorem preparation_mono : Monotone (fun n : ℕ => MeasuredVertexReplicaPreparation.budget n) :=
  fun _ _ => MeasuredVertexReplicaPreparation.budget_mono

def run : Runner := runUsing MeasuredVertexReplicaPreparation.prepare

theorem run_charge {n b : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits)
    (fits : InputFits D b) :
    ∃ fee ≤ MeasuredVertexReplicaPreparation.budget n+AddressedHeapRationalResidual.budget n b,
      run mode T D tape=
        ((runWithSurvivorPreparation mode T D tape).1,(runWithSurvivorPreparation mode T D tape).2+fee) :=
  runUsing_charge MeasuredVertexReplicaPreparation.prepare _ preparation_mono
    MeasuredVertexReplicaPreparation.prepare_charge mode T D tape fits

theorem run_observe : Runner.Sound run :=
  runUsing_observe MeasuredVertexReplicaPreparation.prepare _ preparation_mono MeasuredVertexReplicaPreparation.prepare_charge

theorem run_accounted : Runner.Accounted run :=
  runUsing_accounted MeasuredVertexReplicaPreparation.prepare _ preparation_mono MeasuredVertexReplicaPreparation.prepare_charge

theorem run_polynomial : Runner.PolynomialWork run :=
  runUsing_polynomial MeasuredVertexReplicaPreparation.prepare _ preparation_mono MeasuredVertexReplicaPreparation.prepare_charge
    (MeasuredVertexReplicaPreparation.budget X) (fun fit => by
      rw [MeasuredVertexReplicaPreparation.budget_eval,eval_X]
      exact MeasuredVertexReplicaPreparation.budget_mono fit)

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

private theorem replica_mono : Monotone (fun n : ℕ => AddressedHeapReplicaPreparation.budget n) :=
  fun _ _ => AddressedHeapReplicaPreparation.budget_mono

def runWithAddressedReplica : Runner := runUsing AddressedHeapReplicaPreparation.prepare

theorem runWithAddressedReplica_observe : Runner.Sound runWithAddressedReplica :=
  runUsing_observe AddressedHeapReplicaPreparation.prepare _ replica_mono AddressedHeapReplicaPreparation.prepare_charge

theorem runWithAddressedReplica_accounted : Runner.Accounted runWithAddressedReplica :=
  runUsing_accounted AddressedHeapReplicaPreparation.prepare _ replica_mono AddressedHeapReplicaPreparation.prepare_charge

theorem runWithAddressedReplica_polynomial : Runner.PolynomialWork runWithAddressedReplica :=
  runUsing_polynomial AddressedHeapReplicaPreparation.prepare _ replica_mono AddressedHeapReplicaPreparation.prepare_charge
    (AddressedHeapReplicaPreparation.budget X) (fun fit => by
      rw [AddressedHeapReplicaPreparation.budget_eval,eval_X]
      exact AddressedHeapReplicaPreparation.budget_mono fit)

def vertexWithAddressedReplica (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  AddressedReplicaPairedWires.vertexUsing runWithAddressedReplica κ source tape

def edgeWithAddressedReplica (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  AddressedReplicaPairedWires.edgeUsing runWithAddressedReplica κ source tape

theorem vertexWithAddressedReplica_value (κ : ℕ) (source tape : Bits) :
    (vertexWithAddressedReplica κ source tape).1=(vertex κ source tape).1 :=
  (AddressedReplicaPairedWires.vertexUsing_value runWithAddressedReplica runWithAddressedReplica_observe
    runWithAddressedReplica_accounted runWithAddressedReplica_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.vertexUsing_value run run_observe run_accounted run_polynomial κ source tape).symm

theorem edgeWithAddressedReplica_value (κ : ℕ) (source tape : Bits) :
    (edgeWithAddressedReplica κ source tape).1=(edge κ source tape).1 :=
  (AddressedReplicaPairedWires.edgeUsing_value runWithAddressedReplica runWithAddressedReplica_observe
    runWithAddressedReplica_accounted runWithAddressedReplica_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.edgeUsing_value run run_observe run_accounted run_polynomial κ source tape).symm

theorem vertexWithAddressedReplica_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithAddressedReplica κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.vertexUsing_polynomial runWithAddressedReplica runWithAddressedReplica_observe
    runWithAddressedReplica_accounted runWithAddressedReplica_polynomial

theorem edgeWithAddressedReplica_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithAddressedReplica κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.edgeUsing_polynomial runWithAddressedReplica runWithAddressedReplica_observe
    runWithAddressedReplica_accounted runWithAddressedReplica_polynomial

end DirectedFlowCutGap.AddressedRationalPairedWires
