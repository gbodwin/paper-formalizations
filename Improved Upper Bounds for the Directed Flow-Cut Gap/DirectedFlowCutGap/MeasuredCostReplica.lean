import DirectedFlowCutGap.BinaryUniformChainControl
import DirectedFlowCutGap.MeasuredSurvivorMatrix

/-! Share the measured clone enumeration with the uniform chain and read
the original adjacency and weight fields for the parallel cost replica. -/
namespace DirectedFlowCutGap.MeasuredCostReplica

open EncodedUnitCostReplication
open MeasuredSurvivorMatrix (Builder)
open RawNonnegativeRational (Code)
open BinaryUniformChainControl (cloneRowsMeasured cloneRowsMeasured_value cloneRowsMeasured_paid cloneRowsBudget)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)

private def field {m N : ℕ} {k : Vector ℕ m} (D : Input m) (labels : Vector (Clone k) N)
    (i : Fin N) : ((Fin m × Code) × ℕ) × ℕ :=
  let label := BinaryVectorAccess.read labels i
  let weight := BinaryVectorAccess.read D.weights label.1.1
  (((label.1.1,weight.1),0),label.2+weight.2+4)

private theorem field_value {m N : ℕ} {k : Vector ℕ m} (D : Input m) (labels : Vector (Clone k) N)
    (i : Fin N) : (field D labels i).1=(((labels[i.val]).1,D.weights[(labels[i.val]).1.val]),0) := by
  simp only [field,BinaryVectorAccess.read_value]

private def fieldBudget {R : Type*} [Semiring R] (B : R) : R := 2*BinaryVectorAccess.budget B+4

private theorem field_paid {m N B : ℕ} {k : Vector ℕ m} (D : Input m) (labels : Vector (Clone k) N)
    (vertices : m ≤ B) (clones : N ≤ B) (i : Fin N) : (field D labels i).2 ≤ fieldBudget B := by
  let label := BinaryVectorAccess.read labels i
  have first := BinaryVectorAccess.read_paid labels i ((BinaryNaturalOperations.size_le_self N).trans clones)
  have second := BinaryVectorAccess.read_paid D.weights label.1.1
    ((BinaryNaturalOperations.size_le_self m).trans vertices)
  change (BinaryVectorAccess.read labels i).2+(BinaryVectorAccess.read D.weights label.1.1).2+4 ≤ _
  unfold fieldBudget
  omega

private def fromRows (matrix : Builder) {m : ℕ} {k : Vector ℕ m} (D : Input m) (rows : List (Clone k) × ℕ)
    (size : rows.1.length=(cloneList k).length) : Replica k × ℕ :=
  let N := rows.1.length
  let labels : Vector (Clone k) N := ⟨rows.1.toArray,by simp [N]⟩
  let values := runWithChildWork (field D labels)
  let parents := values.1.1.map Prod.fst
  let adj := matrix D.adjacency parents
  ({ labels := size ▸ labels
     adjacency := size ▸ adj.1
     weights := size ▸ values.1.1.map Prod.snd
     costs := Vector.replicate _ Code.one
     work := rows.2+10*m+40*N^2+40*N+20 },
    values.2+adj.2+40*N+10*m+20)

private theorem fromRows_value (matrix : Builder) (sound : Builder.Sound matrix) {m : ℕ} {k : Vector ℕ m} (D : Input m) (rows : List (Clone k) × ℕ)
    (size : rows.1.length=(cloneList k).length) (same : rows=cloneRows k (List.finRange m)) :
    (fromRows matrix D rows size).1=materialize D k := by
  subst rows
  have adjacency {j : ℕ} (labels : Vector (Fin m) j) :
      (matrix D.adjacency labels).1=(Vector.ofFn fun i => Vector.ofFn fun h =>
        D.adjacency[labels[i.val].val][labels[h.val].val]) :=
    (sound D.adjacency labels).trans (MeasuredSurvivorMatrix.run_value D.adjacency labels)
  simp only [fromRows,materialize,adjacency,runWithChildWork_value,
    field_value,Vector.map_ofFn,Function.comp_def,Vector.getElem_ofFn]
  rfl

def buildUsing (matrix : Builder) {m : ℕ} (D : Input m) (k : Vector ℕ m) : Replica k × ℕ :=
  let rows := cloneRowsMeasured k
  let ready := fromRows matrix D rows.1 (congrArg (fun data => data.1.length) (cloneRowsMeasured_value k))
  (ready.1,rows.2+ready.2)

def build {m : ℕ} (D : Input m) (k : Vector ℕ m) : Replica k × ℕ := buildUsing MeasuredSurvivorMatrix.run D k

theorem buildUsing_value (matrix : Builder) (sound : Builder.Sound matrix) {m : ℕ} (D : Input m) (k : Vector ℕ m) :
    (buildUsing matrix D k).1=materialize D k :=
  fromRows_value matrix sound D (cloneRowsMeasured k).1 _ (cloneRowsMeasured_value k)

theorem build_value {m : ℕ} (D : Input m) (k : Vector ℕ m) : (build D k).1=materialize D k :=
  buildUsing_value MeasuredSurvivorMatrix.run MeasuredSurvivorMatrix.run_sound D k

def budgetWithMatrix {R : Type*} [Semiring R] (B matrixFee : R) : R :=
  cloneRowsBudget B+(childCeiling B 0 (fieldBudget B)+matrixFee+40*B+10*B+20)

def budget {R : Type*} [Semiring R] (B : R) : R := budgetWithMatrix B (MeasuredSurvivorMatrix.budget B)

private theorem fromRows_paid (matrix : Builder) {m B matrixFee : ℕ} {k : Vector ℕ m} (D : Input m) (rows : List (Clone k) × ℕ)
    (size : rows.1.length=(cloneList k).length) (vertices : m ≤ B) (clones : rows.1.length ≤ B)
    (matrixPaid : ∀ {j : ℕ} (labels : Vector (Fin m) j), j ≤ B → (matrix D.adjacency labels).2 ≤ matrixFee) :
    (fromRows matrix D rows size).2 ≤ childCeiling B 0 (fieldBudget B)+matrixFee+40*B+10*B+20 := by
  let N := rows.1.length
  let labels : Vector (Clone k) N := ⟨rows.1.toArray,by simp [N]⟩
  let values := runWithChildWork (field D labels)
  let parents := values.1.1.map Prod.fst
  have zero (i : Fin N) : (field D labels i).1.2 ≤ 0 := by simp only [field_value,le_rfl]
  have fields := (runWithChildWork_paid (field D labels) zero (field_paid D labels vertices clones)).trans
    (childBudget_le _ _ _)
  have more : childCeiling N 0 (fieldBudget B) ≤ childCeiling B 0 (fieldBudget B) := by
    unfold childCeiling
    gcongr
  have edge := matrixPaid parents clones
  change values.2+(matrix D.adjacency parents).2+40*N+10*m+20 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (fields.trans more) edge)
    (Nat.mul_le_mul_left 40 clones)) (Nat.mul_le_mul_left 10 vertices)) 20

theorem buildUsing_paid (matrix : Builder) {m B matrixFee : ℕ} (D : Input m) (k : Vector ℕ m) (vertices : m ≤ B)
    (clones : (cloneList k).length ≤ B)
    (matrixPaid : ∀ {j : ℕ} (labels : Vector (Fin m) j), j ≤ B → (matrix D.adjacency labels).2 ≤ matrixFee) :
    (buildUsing matrix D k).2 ≤ budgetWithMatrix B matrixFee := by
  have size : (cloneRowsMeasured k).1.1.length=(cloneList k).length :=
    congrArg (fun data => data.1.length) (cloneRowsMeasured_value k)
  exact Nat.add_le_add (cloneRowsMeasured_paid k vertices clones)
    (fromRows_paid matrix D _ size vertices (size.le.trans clones) matrixPaid)

theorem build_paid {m B : ℕ} (D : Input m) (k : Vector ℕ m) (vertices : m ≤ B)
    (clones : (cloneList k).length ≤ B) : (build D k).2 ≤ budget B :=
  buildUsing_paid MeasuredSurvivorMatrix.run D k vertices clones
    (fun labels fit => MeasuredSurvivorMatrix.run_paid_of_dimensions D.adjacency labels vertices fit)

theorem budgetWithMatrix_mono {B C fee cap : ℕ} (width : B ≤ C) (matrix : fee ≤ cap) :
    budgetWithMatrix B fee ≤ budgetWithMatrix C cap := by
  unfold budgetWithMatrix fieldBudget childCeiling BinaryVectorAccess.budget
  have labels := BinaryUniformChainControl.cloneRowsBudget_mono width
  gcongr

theorem budgetWithMatrix_eval (B fee : Polynomial ℕ) (x : ℕ) :
    (budgetWithMatrix B fee).eval x=budgetWithMatrix (B.eval x) (fee.eval x) := by
  simp [budgetWithMatrix,fieldBudget,childCeiling,BinaryUniformChainControl.cloneRowsBudget_eval,
    BinaryVectorAccess.budget]

theorem budget_mono {B C : ℕ} (width : B ≤ C) : budget B ≤ budget C :=
  budgetWithMatrix_mono width (MeasuredSurvivorMatrix.budget_mono width)

theorem budget_eval (B : Polynomial ℕ) (x : ℕ) : (budget B).eval x=budget (B.eval x) := by
  simp only [budget,budgetWithMatrix_eval,MeasuredSurvivorMatrix.budget_eval]

end DirectedFlowCutGap.MeasuredCostReplica
