import DirectedFlowCutGap.AddressedSurvivorMatrix
import DirectedFlowCutGap.MeasuredHeavyResidual

/-! Use the actual addressed adjacency reads in the heavy-vertex reduction.
The retained Boolean labels and rational fields share the reference layout. -/
namespace DirectedFlowCutGap.AddressedHeapHeavyResidual

open RetainedGridState (PairFlags)
open EncodedUnitCostReplication (Input)
open EncodedHeavyVertexPreparation (Residual)
open MeasuredHeavyResidual (MatrixBuilder budgetWithMatrix)

def matrix : MatrixBuilder := fun {m k} (D : PairFlags m) (labels : Vector (Fin m) k) =>
  let read := AddressedSurvivorMatrix.run D labels
  (read.1.getD (Vector.replicate k (Vector.replicate k false)),read.2)

theorem matrix_value : MatrixBuilder.Sound matrix := by
  intro m k D labels
  obtain ⟨_,_,same⟩ := AddressedSurvivorMatrix.run_spec D labels
  simp only [matrix,same,Option.getD_some]

private def matrixBudget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedSurvivorMatrix.budget n n+12*n*n+8

theorem matrix_paid {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) (fit : k ≤ m) :
    (matrix D labels).2 ≤ matrixBudget m := by
  obtain ⟨fee,paid,same⟩ := AddressedSurvivorMatrix.run_spec D labels
  have larger : 12*k*k ≤ 12*m*m := by gcongr
  change (AddressedSurvivorMatrix.run D labels).2 ≤ _
  rw [same]
  exact paid.trans (Nat.add_le_add_right
    (Nat.add_le_add (AddressedSurvivorMatrix.budget_mono le_rfl fit) larger) 8)

def prepare {n : ℕ} (D : Input n) : ((Residual n × ℕ) × ℕ) × ℕ := MeasuredHeavyResidual.prepareUsing matrix D

def budget {R : Type*} [Semiring R] (n : R) : R := budgetWithMatrix n (matrixBudget n)

theorem prepare_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ budget n, prepare D=(BinaryHeavyPreparation.prepare D,fee) :=
  MeasuredHeavyResidual.prepareUsing_charge matrix matrix_value D (fun labels fit => matrix_paid D.adjacency labels fit)

theorem budget_mono {n m : ℕ} (fit : n ≤ m) : budget n ≤ budget m := by
  apply MeasuredHeavyResidual.budgetWithMatrix_mono fit
  have cost := AddressedSurvivorMatrix.budget_mono fit fit
  unfold matrixBudget
  gcongr

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,MeasuredHeavyResidual.budgetWithMatrix_eval,matrixBudget,AddressedSurvivorMatrix.budget_eval,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]

end DirectedFlowCutGap.AddressedHeapHeavyResidual
