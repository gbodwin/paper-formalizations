import DirectedFlowCutGap.AddressedCostReplica
import DirectedFlowCutGap.MeasuredVertexReplicaPreparation

/-! The positive-objective branch uses addressed reads for the Boolean cells
of its expanded cost replica. The zero branch and reference fees are retained. -/
namespace DirectedFlowCutGap.AddressedHeapReplicaPreparation

open EncodedUnitCostReplication (Input)
open EncodedUnitCostPreparation (Reduction)
open BinaryPortPreparation (prepareAndReduceMeasuredSurvivors)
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

end DirectedFlowCutGap.AddressedHeapReplicaPreparation
