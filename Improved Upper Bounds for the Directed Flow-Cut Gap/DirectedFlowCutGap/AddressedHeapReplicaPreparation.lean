import DirectedFlowCutGap.AddressedCostReplica
import DirectedFlowCutGap.MeasuredVertexReplicaPreparation

/-! The positive-objective branch uses addressed reads for the Boolean cells
of its expanded cost replica. The zero branch and reference fees are retained. -/
namespace DirectedFlowCutGap.AddressedHeapReplicaPreparation

open EncodedUnitCostReplication (Input)
open EncodedUnitCostPreparation (Reduction)
open BinaryPortPreparation (buildWithSurvivorMatrix prepareAndReduceClosedLayout prepareAndReduceMeasuredSurvivors)
open MeasuredVertexReplicaPreparation (dimension)

def prepare {n : ℕ} (D : Input n) : (Reduction n × ℕ) × ℕ :=
  MeasuredVertexReplicaPreparation.prepareUsing AddressedCostReplica.build D

def budget {R : Type*} [Semiring R] (n : R) : R := AddressedCostReplica.budget (dimension n)

theorem prepare_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ budget n,
      prepare D=((prepareAndReduceMeasuredSurvivors D).1,(prepareAndReduceMeasuredSurvivors D).2+fee) :=
  MeasuredVertexReplicaPreparation.prepareUsing_charge AddressedCostReplica.build
    (fun input counts => AddressedCostReplica.build_value input counts) D
    (fun input counts vertices copies => AddressedCostReplica.build_paid input counts vertices copies)

theorem budget_mono {n m : ℕ} (size : n ≤ m) : budget n ≤ budget m :=
  AddressedCostReplica.budget_mono (MeasuredVertexReplicaPreparation.dimension_mono size)

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,AddressedCostReplica.budget_eval,MeasuredVertexReplicaPreparation.dimension_eval]

def prepareWithPortReads {n : ℕ} (D : Input n) : (Reduction n × ℕ) × ℕ :=
  MeasuredVertexReplicaPreparation.prepareWithBuilders
    (buildWithSurvivorMatrix AddressedHeapHeavyResidual.matrix) AddressedCostReplica.build D

private def portBudget {R : Type*} [Semiring R] (n : R) : R :=
  MeasuredSurvivorPreparation.budgetWithMatrix n (AddressedHeapHeavyResidual.matrixBudget (3*n))

def budgetWithPortReads {R : Type*} [Semiring R] (n : R) : R := portBudget n+budget n

theorem prepareWithPortReads_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ budgetWithPortReads n, prepareWithPortReads D=(prepareAndReduceClosedLayout D,fee) :=
  MeasuredVertexReplicaPreparation.prepareWithBuilders_charge
    (buildWithSurvivorMatrix AddressedHeapHeavyResidual.matrix) AddressedCostReplica.build
    (fun input counts => AddressedCostReplica.build_value input counts) D
    (BinaryPortPreparation.buildWithSurvivorMatrix_charge AddressedHeapHeavyResidual.matrix
      AddressedHeapHeavyResidual.matrix_value D AddressedHeapHeavyResidual.matrix_paid)
    (fun input counts vertices copies => AddressedCostReplica.build_paid input counts vertices copies)

theorem budgetWithPortReads_mono {n m : ℕ} (fit : n ≤ m) : budgetWithPortReads n ≤ budgetWithPortReads m :=
  Nat.add_le_add (MeasuredSurvivorPreparation.budgetWithMatrix_mono fit
    (AddressedHeapHeavyResidual.matrixBudget_mono (Nat.mul_le_mul_left 3 fit))) (budget_mono fit)

theorem budgetWithPortReads_eval (n : Polynomial ℕ) (x : ℕ) :
    (budgetWithPortReads n).eval x=budgetWithPortReads (n.eval x) := by
  simp only [budgetWithPortReads,portBudget,Polynomial.eval_add,MeasuredSurvivorPreparation.budgetWithMatrix_eval,
    AddressedHeapHeavyResidual.matrixBudget_eval,Polynomial.eval_mul,Polynomial.eval_ofNat,budget_eval]

end DirectedFlowCutGap.AddressedHeapReplicaPreparation
