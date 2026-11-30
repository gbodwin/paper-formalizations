import DirectedFlowCutGap.BinaryUniformChainControl
import DirectedFlowCutGap.MeasuredSurvivorMatrix

/-! Share the measured clone enumeration with the uniform chain and read
the original adjacency and weight fields for the parallel cost replica. -/
namespace DirectedFlowCutGap.MeasuredCostReplica

open EncodedUnitCostReplication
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

private def fromRows {m : ℕ} {k : Vector ℕ m} (D : Input m) (rows : List (Clone k) × ℕ)
    (size : rows.1.length=(cloneList k).length) : Replica k × ℕ :=
  let N := rows.1.length
  let labels : Vector (Clone k) N := ⟨rows.1.toArray,by simp [N]⟩
  let values := runWithChildWork (field D labels)
  let parents := values.1.1.map Prod.fst
  let adj := MeasuredSurvivorMatrix.run D.adjacency parents
  ({ labels := size ▸ labels
     adjacency := size ▸ adj.1
     weights := size ▸ values.1.1.map Prod.snd
     costs := Vector.replicate _ Code.one
     work := rows.2+10*m+40*N^2+40*N+20 },
    values.2+adj.2+40*N+10*m+20)

private theorem fromRows_value {m : ℕ} {k : Vector ℕ m} (D : Input m) (rows : List (Clone k) × ℕ)
    (size : rows.1.length=(cloneList k).length) (same : rows=cloneRows k (List.finRange m)) :
    (fromRows D rows size).1=materialize D k := by
  subst rows
  simp only [fromRows,materialize,MeasuredSurvivorMatrix.run_value,runWithChildWork_value,
    field_value,Vector.map_ofFn,Function.comp_def,Vector.getElem_ofFn]
  rfl

def build {m : ℕ} (D : Input m) (k : Vector ℕ m) : Replica k × ℕ :=
  let rows := cloneRowsMeasured k
  let ready := fromRows D rows.1 (congrArg (fun data => data.1.length) (cloneRowsMeasured_value k))
  (ready.1,rows.2+ready.2)

theorem build_value {m : ℕ} (D : Input m) (k : Vector ℕ m) : (build D k).1=materialize D k :=
  fromRows_value D (cloneRowsMeasured k).1 _ (cloneRowsMeasured_value k)

def budget {R : Type*} [Semiring R] (B : R) : R :=
  cloneRowsBudget B+(childCeiling B 0 (fieldBudget B)+MeasuredSurvivorMatrix.budget B+40*B+10*B+20)

private theorem fromRows_paid {m B : ℕ} {k : Vector ℕ m} (D : Input m) (rows : List (Clone k) × ℕ)
    (size : rows.1.length=(cloneList k).length) (vertices : m ≤ B) (clones : rows.1.length ≤ B) :
    (fromRows D rows size).2 ≤ childCeiling B 0 (fieldBudget B)+MeasuredSurvivorMatrix.budget B+40*B+10*B+20 := by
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
  have edge := MeasuredSurvivorMatrix.run_paid_of_dimensions D.adjacency parents vertices clones
  change values.2+(MeasuredSurvivorMatrix.run D.adjacency parents).2+40*N+10*m+20 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (fields.trans more) edge)
    (Nat.mul_le_mul_left 40 clones)) (Nat.mul_le_mul_left 10 vertices)) 20

theorem build_paid {m B : ℕ} (D : Input m) (k : Vector ℕ m) (vertices : m ≤ B)
    (clones : (cloneList k).length ≤ B) : (build D k).2 ≤ budget B := by
  have size : (cloneRowsMeasured k).1.1.length=(cloneList k).length :=
    congrArg (fun data => data.1.length) (cloneRowsMeasured_value k)
  exact Nat.add_le_add (cloneRowsMeasured_paid k vertices clones)
    (fromRows_paid D _ size vertices (size.le.trans clones))

theorem budget_mono {B C : ℕ} (width : B ≤ C) : budget B ≤ budget C := by
  unfold budget fieldBudget childCeiling BinaryVectorAccess.budget
  have labels := BinaryUniformChainControl.cloneRowsBudget_mono width
  have matrix := MeasuredSurvivorMatrix.budget_mono width
  gcongr

theorem budget_eval (B : Polynomial ℕ) (x : ℕ) : (budget B).eval x=budget (B.eval x) := by
  simp only [budget,fieldBudget,childCeiling,BinaryUniformChainControl.cloneRowsBudget_eval,
    MeasuredSurvivorMatrix.budget_eval,BinaryVectorAccess.budget,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_zero,Polynomial.eval_one]

end DirectedFlowCutGap.MeasuredCostReplica
