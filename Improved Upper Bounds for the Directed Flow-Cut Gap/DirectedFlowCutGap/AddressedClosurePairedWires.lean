import DirectedFlowCutGap.AddressedPortPairedWires
import DirectedFlowCutGap.AddressedShortcutMatrix

/-! Route the original paired solvers through the addressed shortcut
closure. The actual closure fee replaces the earlier preparation counter. -/
namespace DirectedFlowCutGap.AddressedClosurePairedWires

open BinaryArithmetic (Bits)
open Polynomial
open EncodedUnitCostReplication (Input)
open VertexReductionWidths (InputFits)
open AddressedVertexRounding (Runner)
open AddressedClosedPortLayoutRounding (runFinal)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedHeapReplicaPreparation (budgetWithPortReads)
open BinaryUniformChainControl (materializeClosed materializeClosed_value materializeClosed_paid closedBudget)
open AddressedCompactIntegerCutoff (runBinary)
open PhysicalCoverAccess (Read)
open PaidVertexRounding (MeasuredPreparation PreparationWorkRefines PreparationAccountingRefines closedLayoutPreparation)

private def portBuilder : BinaryPortPreparation.MeasuredBuilder :=
  BinaryPortPreparation.buildWithClosure AddressedShortcutMatrix.run AddressedHeapHeavyResidual.matrix

def prepare : MeasuredPreparation := fun D =>
  MeasuredVertexReplicaPreparation.prepareWithBuilders portBuilder AddressedCostReplica.build D

def budget {R : Type*} [Semiring R] (n : R) : R := AddressedShortcutMatrix.budget (3*n)+budgetWithPortReads n

theorem prepare_refines : PreparationWorkRefines prepare closedLayoutPreparation (fun n => budget n) := by
  intro n D
  obtain ⟨work,fee,same,workPaid,extraPaid⟩ := MeasuredVertexReplicaPreparation.prepareWithBuilders_work
    portBuilder AddressedCostReplica.build (fun P counts => AddressedCostReplica.build_value P counts) D
    (BinaryPortPreparation.buildWithClosure_charge AddressedShortcutMatrix.run AddressedHeapHeavyResidual.matrix
      AddressedHeapHeavyResidual.matrix_value D AddressedShortcutMatrix.run_matches AddressedShortcutMatrix.run_paid
      AddressedHeapHeavyResidual.matrix_paid)
    (fun P counts vertices copies => AddressedCostReplica.build_paid P counts vertices copies)
  refine ⟨work,fee,?_,?_⟩
  · let prior := BinaryPortPreparation.prepareAndReduceClosedLayout D
    change MeasuredVertexReplicaPreparation.prepareWithBuilders portBuilder AddressedCostReplica.build D=
      ((prior.1.withPreparationWork work,prior.2),0+fee)
    rw [Nat.zero_add]
    exact same
  · change fee ≤ budgetWithPortReads n at extraPaid
    change work+fee ≤ (BinaryPortPreparation.prepareAndReduceClosedLayout D).1.prepared.work+
      (AddressedShortcutMatrix.budget (3*n)+budgetWithPortReads n)
    exact (Nat.add_le_add workPaid extraPaid).trans (by rw [Nat.add_assoc])

theorem budget_mono {n m : ℕ} (fit : n ≤ m) : budget n ≤ budget m :=
  Nat.add_le_add (AddressedShortcutMatrix.budget_mono (Nat.mul_le_mul_left 3 fit))
    (AddressedHeapReplicaPreparation.budgetWithPortReads_mono fit)

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,AddressedShortcutMatrix.budget_eval,AddressedHeapReplicaPreparation.budgetWithPortReads_eval,
    eval_add,eval_mul,eval_ofNat]

def run : Runner := AddressedRationalPairedWires.runUsing prepare

theorem runUsing_refines (prepare : MeasuredPreparation) (bound : ℕ → ℕ) (mono : Monotone bound)
    (correct : PreparationAccountingRefines prepare closedLayoutPreparation bound) {n b : ℕ}
    (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : Bits) (fits : InputFits D b) :
    let next := AddressedRationalPairedWires.runUsing prepare mode T D tape
    next.1.map PhysicalIntegerRounding.Result.observe=
      (runFinal mode T D tape).1.map PhysicalIntegerRounding.Result.observe ∧
    next.2 ≤ (runFinal mode T D tape).2+(bound n+AddressedHeapRationalResidual.budget n b) := by
  simpa only [AddressedRationalPairedWires.runUsing,runFinal,PaidVertexRounding.runnerUsingMeasuredPreparation_closedLayout] using
    PaidVertexRounding.runnerUsingMeasuredPreparation_refines_accounting prepare closedLayoutPreparation
      AddressedHeapRationalResidual.prepare bound mono correct
      materializeClosed runBinary mode T D tape (AddressedHeapRationalResidual.budget n b)
      (AddressedHeapRationalResidual.prepare_charge D fits)

theorem runUsing_observe (prepare : MeasuredPreparation) (bound : ℕ → ℕ) (mono : Monotone bound)
    (correct : PreparationAccountingRefines prepare closedLayoutPreparation bound) :
    Runner.Sound (AddressedRationalPairedWires.runUsing prepare) := by
  intro n mode T D tape
  obtain ⟨_,width⟩ := AddressedRationalPairedWires.finiteWidth D
  exact (runUsing_refines prepare bound mono correct mode T D tape width).1.trans
    (AddressedClosedPortLayoutRounding.runFinal_observe mode T D tape)

theorem runUsing_accounted (prepare : MeasuredPreparation) : Runner.Accounted (AddressedRationalPairedWires.runUsing prepare) := by
  intro n mode T D tape out reached
  exact PaidVertexRounding.runnerUsingMeasuredPreparation_result_paid prepare AddressedHeapRationalResidual.prepare
    materializeClosed closedBudget materializeClosed_value materializeClosed_paid runBinary
    (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)
    mode T D tape out reached

theorem runUsing_polynomial (prepare : MeasuredPreparation) (bound : ℕ → ℕ) (mono : Monotone bound)
    (correct : PreparationAccountingRefines prepare closedLayoutPreparation bound) (cost : Polynomial ℕ)
    (costFit : ∀ {n y : ℕ}, n ≤ y → bound n ≤ cost.eval y) :
    Runner.PolynomialWork (AddressedRationalPairedWires.runUsing prepare) := by
  obtain ⟨base,paid⟩ := AddressedClosedPortLayoutRounding.runFinal_polynomial_bound
  let widthCap : Polynomial ℕ := X+1+PhysicalSourceDispatch.instructionPolynomial
  refine ⟨base+(cost+AddressedHeapRationalResidual.budget X widthCap),?_⟩
  intro n b T y dimension trials width mode D fits tape
  have work := (runUsing_refines prepare bound mono correct mode T D tape fits).2
  change (AddressedRationalPairedWires.runUsing prepare mode T D tape).2 ≤ _
  simp only [eval_add,AddressedHeapRationalResidual.budget_eval,widthCap,eval_X,eval_one]
  exact work.trans (Nat.add_le_add (paid dimension trials width mode D fits tape)
    (Nat.add_le_add (costFit dimension) (AddressedHeapRationalResidual.budget_mono dimension width)))

theorem run_refines {n b : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : Input n) (tape : Bits) (fits : InputFits D b) :
    (run mode T D tape).1.map PhysicalIntegerRounding.Result.observe=
      (runFinal mode T D tape).1.map PhysicalIntegerRounding.Result.observe ∧
    (run mode T D tape).2 ≤ (runFinal mode T D tape).2+(budget n+AddressedHeapRationalResidual.budget n b) :=
  runUsing_refines prepare _ (fun _ _ => budget_mono) prepare_refines.accounting mode T D tape fits

theorem run_observe : Runner.Sound run :=
  runUsing_observe prepare _ (fun _ _ => budget_mono) prepare_refines.accounting

theorem run_accounted : Runner.Accounted run := runUsing_accounted prepare

theorem run_polynomial : Runner.PolynomialWork run :=
  runUsing_polynomial prepare _ (fun _ _ => budget_mono) prepare_refines.accounting (budget X) (fun fit => by
    rw [budget_eval,eval_X]
    exact budget_mono fit)

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput := AddressedReplicaPairedWires.vertexUsing run κ source tape
def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput := AddressedReplicaPairedWires.edgeUsing run κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedPortPairedWires.vertex κ source tape).1 :=
  (AddressedReplicaPairedWires.vertexUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.vertexUsing_value AddressedPortPairedWires.run AddressedPortPairedWires.run_observe
      AddressedPortPairedWires.run_accounted AddressedPortPairedWires.run_polynomial κ source tape).symm

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedPortPairedWires.edge κ source tape).1 :=
  (AddressedReplicaPairedWires.edgeUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.edgeUsing_value AddressedPortPairedWires.run AddressedPortPairedWires.run_observe
      AddressedPortPairedWires.run_accounted AddressedPortPairedWires.run_polynomial κ source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.vertexUsing_polynomial run run_observe run_accounted run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.edgeUsing_polynomial run run_observe run_accounted run_polynomial

end DirectedFlowCutGap.AddressedClosurePairedWires
