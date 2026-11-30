import DirectedFlowCutGap.MeasuredCostReplica
import DirectedFlowCutGap.AddressedHeapHeavyResidual

/-! The cost replica reads its Boolean cells from the original addressed
matrix, including repeat occurrences of a parent. -/
namespace DirectedFlowCutGap.AddressedCostReplica

open EncodedUnitCostReplication (Input Replica cloneList materialize)
open MeasuredSurvivorMatrix (Builder)
open AddressedHeapHeavyResidual (matrix matrix_value matrixBudget)

def build {m : ℕ} (D : Input m) (k : Vector ℕ m) : Replica k × ℕ := MeasuredCostReplica.buildUsing matrix D k

theorem build_value {m : ℕ} (D : Input m) (k : Vector ℕ m) : (build D k).1=materialize D k :=
  MeasuredCostReplica.buildUsing_value matrix (show Builder.Sound matrix from matrix_value) D k

def budget {R : Type*} [Semiring R] (B : R) : R := MeasuredCostReplica.budgetWithMatrix B (matrixBudget B)

theorem build_paid {m B : ℕ} (D : Input m) (k : Vector ℕ m) (vertices : m ≤ B)
    (copies : (cloneList k).length ≤ B) : (build D k).2 ≤ budget B :=
  MeasuredCostReplica.buildUsing_paid matrix D k vertices copies
    (fun labels fit => AddressedHeapHeavyResidual.matrix_paid_of_bounds D.adjacency labels vertices fit)

theorem budget_mono {B C : ℕ} (fit : B ≤ C) : budget B ≤ budget C :=
  MeasuredCostReplica.budgetWithMatrix_mono fit (AddressedHeapHeavyResidual.matrixBudget_mono fit)

theorem budget_eval (B : Polynomial ℕ) (x : ℕ) : (budget B).eval x=budget (B.eval x) := by
  simp only [budget,MeasuredCostReplica.budgetWithMatrix_eval,AddressedHeapHeavyResidual.matrixBudget_eval]

def buildReusingPack {m : ℕ} (D : Input m) (k : Vector ℕ m) : Replica k × ℕ :=
  MeasuredCostReplica.buildUsing AddressedHeapHeavyResidual.matrixReusingPack D k

theorem buildReusingPack_value {m : ℕ} (D : Input m) (k : Vector ℕ m) :
    (buildReusingPack D k).1=materialize D k :=
  MeasuredCostReplica.buildUsing_value AddressedHeapHeavyResidual.matrixReusingPack
    AddressedHeapHeavyResidual.matrixReusingPack_value D k

theorem buildReusingPack_paid {m B : ℕ} (D : Input m) (k : Vector ℕ m) (vertices : m ≤ B)
    (copies : (cloneList k).length ≤ B) : (buildReusingPack D k).2 ≤ budget B :=
  MeasuredCostReplica.buildUsing_paid AddressedHeapHeavyResidual.matrixReusingPack D k vertices copies
    (fun labels fit => AddressedHeapHeavyResidual.matrixReusingPack_paid_of_bounds D.adjacency labels vertices fit)

end DirectedFlowCutGap.AddressedCostReplica
