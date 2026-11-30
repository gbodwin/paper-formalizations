import DirectedFlowCutGap.BinaryHeavyPreparation
import DirectedFlowCutGap.MeasuredSurvivorEnumeration
import DirectedFlowCutGap.MeasuredSurvivorMatrix

/-! Materialize the heavy-vertex residual from checked reads of the retained
Boolean labels, adjacency, doubled rational weights and original costs. -/
namespace DirectedFlowCutGap.MeasuredHeavyResidual

open EncodedUnitCostReplication (Input)
open EncodedHeavyVertexPreparation (Residual buildWith)
open RawNonnegativeRational (Code)
open RetainedSurvivorEnumeration (Survivor)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)
open BinaryVertexReductionArithmetic (batch)

private def scalar {n k : ℕ} (D : Input n) (weights : Vector Code n) (labels : Vector (Fin n) k)
    (i : Fin k) : ((Code × Code) × ℕ) × ℕ :=
  let label := BinaryVectorAccess.read labels i
  let weight := BinaryVectorAccess.read weights label.1
  let cost := BinaryVectorAccess.read D.costs label.1
  (((weight.1,cost.1),0),label.2+weight.2+cost.2+4)

private theorem scalar_value {n k : ℕ} (D : Input n) (weights : Vector Code n) (labels : Vector (Fin n) k)
    (i : Fin k) : (scalar D weights labels i).1=((weights[labels[i.val].val],D.costs[labels[i.val].val]),0) := by
  simp only [scalar,BinaryVectorAccess.read_value]

private def scalarBudget {R : Type*} [Semiring R] (n : R) : R := 3*BinaryVectorAccess.budget n+4

private theorem scalar_paid {n k : ℕ} (D : Input n) (weights : Vector Code n) (labels : Vector (Fin n) k)
    (fit : k ≤ n) (i : Fin k) : (scalar D weights labels i).2 ≤ scalarBudget n := by
  let label := BinaryVectorAccess.read labels i
  have first : label.2 ≤ BinaryVectorAccess.budget n :=
    BinaryVectorAccess.read_paid labels i ((BinaryNaturalOperations.size_le_self k).trans fit)
  have width := BinaryNaturalOperations.size_le_self n
  have weight := BinaryVectorAccess.read_paid weights label.1 width
  have cost := BinaryVectorAccess.read_paid D.costs label.1 width
  change label.2+(BinaryVectorAccess.read weights label.1).2+(BinaryVectorAccess.read D.costs label.1).2+4 ≤ _
  unfold scalarBudget
  omega

/-- A backend returns the induced matrix and its recorded charge. -/
abbrev MatrixBuilder := ∀ {m k : ℕ}, RetainedGridState.PairFlags m → Vector (Fin m) k →
  RetainedGridState.PairFlags k × ℕ

def MatrixBuilder.Sound (read : MatrixBuilder) : Prop :=
  ∀ {m k : ℕ} (data : RetainedGridState.PairFlags m) (labels : Vector (Fin m) k),
    (read data labels).1=(MeasuredSurvivorMatrix.run data labels).1

abbrev FieldBuilder := ∀ {n k : ℕ}, Input n → Vector Code n → Vector (Fin n) k →
  (Vector Code k × Vector Code k) × ℕ

def FieldBuilder.Sound (read : FieldBuilder) : Prop :=
  ∀ {n k : ℕ} (D : Input n) (weights : Vector Code n) (labels : Vector (Fin n) k),
    (read D weights labels).1=(Vector.ofFn (fun i => weights[labels[i.val].val]),
      Vector.ofFn (fun i => D.costs[labels[i.val].val]))

private def typedFields : FieldBuilder := fun {_ _} D weights labels =>
  let values := runWithChildWork (scalar D weights labels)
  ((values.1.1.map Prod.fst,values.1.1.map Prod.snd),values.2)

private theorem typedFields_sound : FieldBuilder.Sound typedFields := by
  intro n k D weights labels
  simp only [typedFields,runWithChildWork_value,scalar_value,Vector.map_ofFn,Function.comp_def]

private def fieldsBudget {R : Type*} [Semiring R] (n : R) : R := childCeiling n 0 (scalarBudget n)

private theorem typedFields_paid {n k : ℕ} (D : Input n) (weights : Vector Code n) (labels : Vector (Fin n) k)
    (fit : k ≤ n) : (typedFields D weights labels).2 ≤ fieldsBudget n := by
  let callback := scalar D weights labels
  have fees (i : Fin k) : (callback i).1.2 ≤ 0 := by simp only [callback,scalar_value,le_rfl]
  have values := (runWithChildWork_paid callback fees (scalar_paid D weights labels fit)).trans (childBudget_le _ _ _)
  have larger : childCeiling k 0 (scalarBudget n) ≤ fieldsBudget n := by
    unfold fieldsBudget childCeiling
    gcongr
  exact values.trans larger

private def assemble (read : MatrixBuilder) (fields : FieldBuilder) {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n)
    (found : List (Survivor heavy) × ℕ) : Residual n × ℕ :=
  let k := found.1.length
  let tags : Vector (Survivor heavy) k := ⟨found.1.toArray,by simp [k]⟩
  let labels := tags.map Subtype.val
  let adj := read D.adjacency labels
  let values := fields D weights labels
  ({ size := k, heavy := heavy, labels := labels,
     data := ⟨adj.1,values.1.1,values.1.2⟩,
     work := found.2+40*k^2+75*k+33*n+39 },
   adj.2+values.2+40*k+8)

def buildWithLayout (read : MatrixBuilder) (fields : FieldBuilder) {n : ℕ} (D : Input n) (heavy : Vector Bool n)
    (weights : Vector Code n) : Residual n × ℕ :=
  let found := MeasuredSurvivorEnumeration.run heavy
  let ready := assemble read fields D heavy weights found.1
  (ready.1,found.2+ready.2)

def buildUsing (read : MatrixBuilder) {n : ℕ} (D : Input n) (heavy : Vector Bool n)
    (weights : Vector Code n) : Residual n × ℕ := buildWithLayout read typedFields D heavy weights

def build {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) : Residual n × ℕ :=
  buildUsing MeasuredSurvivorMatrix.run D heavy weights

theorem buildWithLayout_value (read : MatrixBuilder) (sound : MatrixBuilder.Sound read)
    (fields : FieldBuilder) (soundFields : FieldBuilder.Sound fields) {n : ℕ}
    (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (buildWithLayout read fields D heavy weights).1=buildWith D heavy (fun i => weights[i.val]) := by
  have adjacency {k : ℕ} (labels : Vector (Fin n) k) :
      (read D.adjacency labels).1=(Vector.ofFn fun i => Vector.ofFn fun j =>
        D.adjacency[labels[i.val].val][labels[j.val].val]) :=
    (sound D.adjacency labels).trans (MeasuredSurvivorMatrix.run_value D.adjacency labels)
  have readFields {k : ℕ} (labels : Vector (Fin n) k) :
      (fields D weights labels).1=(Vector.ofFn (fun i => weights[labels[i.val].val]),
        Vector.ofFn (fun i => D.costs[labels[i.val].val])) := soundFields D weights labels
  unfold buildWithLayout
  dsimp only
  rw [MeasuredSurvivorEnumeration.run_value]
  simp only [assemble,buildWith,adjacency,readFields]

theorem buildUsing_value (read : MatrixBuilder) (sound : MatrixBuilder.Sound read) {n : ℕ}
    (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (buildUsing read D heavy weights).1=buildWith D heavy (fun i => weights[i.val]) :=
  buildWithLayout_value read sound typedFields typedFields_sound D heavy weights

theorem build_value {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (build D heavy weights).1=buildWith D heavy (fun i => weights[i.val]) :=
  buildUsing_value MeasuredSurvivorMatrix.run (fun _ _ => rfl) D heavy weights

def budgetWithLayout {R : Type*} [Semiring R] (n matrixFee fieldsFee : R) : R :=
  MeasuredSurvivorEnumeration.budget n+(matrixFee+fieldsFee+40*n+8)

def budgetWithMatrix {R : Type*} [Semiring R] (n matrixFee : R) : R :=
  budgetWithLayout n matrixFee (fieldsBudget n)

def budget {R : Type*} [Semiring R] (n : R) : R := budgetWithMatrix n (MeasuredSurvivorMatrix.budget n)

theorem buildWithLayout_paid (read : MatrixBuilder) (fields : FieldBuilder) {n matrixFee fieldsFee : ℕ}
    (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n)
    (matrixPaid : ∀ {k : ℕ} (labels : Vector (Fin n) k), k ≤ n → (read D.adjacency labels).2 ≤ matrixFee)
    (scalarsPaid : ∀ {k : ℕ} (labels : Vector (Fin n) k), k ≤ n → (fields D weights labels).2 ≤ fieldsFee) :
    (buildWithLayout read fields D heavy weights).2 ≤ budgetWithLayout n matrixFee fieldsFee := by
  let found := MeasuredSurvivorEnumeration.run heavy
  let k := found.1.1.length
  let tags : Vector (Survivor heavy) k := ⟨found.1.1.toArray,by simp [k]⟩
  let labels := tags.map Subtype.val
  have fit : k ≤ n := by
    change (MeasuredSurvivorEnumeration.run heavy).1.1.length ≤ _
    rw [MeasuredSurvivorEnumeration.run_value]
    exact RetainedSurvivorEnumeration.labels_length_le heavy
  have kept := MeasuredSurvivorEnumeration.run_paid heavy
  have adj := matrixPaid labels fit
  have values := scalarsPaid labels fit
  change found.2+((read D.adjacency labels).2+(fields D weights labels).2+40*k+8) ≤ _
  exact Nat.add_le_add kept (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add adj values)
    (Nat.mul_le_mul_left 40 fit)) 8)

theorem buildUsing_paid (read : MatrixBuilder) {n fee : ℕ} (D : Input n) (heavy : Vector Bool n)
    (weights : Vector Code n)
    (matrixPaid : ∀ {k : ℕ} (labels : Vector (Fin n) k), k ≤ n → (read D.adjacency labels).2 ≤ fee) :
    (buildUsing read D heavy weights).2 ≤ budgetWithMatrix n fee :=
  buildWithLayout_paid read typedFields D heavy weights matrixPaid (fun labels fit => typedFields_paid D weights labels fit)

theorem build_paid {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (build D heavy weights).2 ≤ budget n :=
  buildUsing_paid MeasuredSurvivorMatrix.run D heavy weights (fun labels fit => MeasuredSurvivorMatrix.run_paid D.adjacency labels fit)

def prepareWithLayout (read : MatrixBuilder) (fields : FieldBuilder) {n : ℕ} (D : Input n) : ((Residual n × ℕ) × ℕ) × ℕ :=
  let t := BinaryCubeThreshold.compute n
  let mask := batch fun i => BinaryRawRational.le t.threshold D.weights[i.val]
  let double := batch fun i => BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]
  let ready := buildWithLayout read fields D mask.1 double.1
  (((ready.1,t.wordWork+ready.1.work+4),t.paid+(mask.2+double.2+6)+4),ready.2)

def prepareUsing (read : MatrixBuilder) {n : ℕ} (D : Input n) : ((Residual n × ℕ) × ℕ) × ℕ :=
  prepareWithLayout read typedFields D

def prepare {n : ℕ} (D : Input n) : ((Residual n × ℕ) × ℕ) × ℕ :=
  prepareUsing MeasuredSurvivorMatrix.run D

/-- The executable uses only the selected raw fields and the selected adjacency. -/
theorem prepareWithLayout_charge (read : MatrixBuilder) (sound : MatrixBuilder.Sound read)
    (fields : FieldBuilder) (soundFields : FieldBuilder.Sound fields) {n matrixFee fieldsFee : ℕ} (D : Input n)
    (matrixPaid : ∀ {k : ℕ} (labels : Vector (Fin n) k), k ≤ n → (read D.adjacency labels).2 ≤ matrixFee)
    (scalarsPaid : ∀ {k : ℕ} (labels : Vector (Fin n) k), k ≤ n →
      let double := batch fun i => BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]
      (fields D double.1 labels).2 ≤ fieldsFee) :
    ∃ fee ≤ budgetWithLayout n matrixFee fieldsFee,
      prepareWithLayout read fields D=(BinaryHeavyPreparation.prepare D,fee) := by
  let t := BinaryCubeThreshold.compute n
  let mask := batch fun i => BinaryRawRational.le t.threshold D.weights[i.val]
  let double := batch fun i => BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]
  refine ⟨(buildWithLayout read fields D mask.1 double.1).2,
    buildWithLayout_paid read fields D mask.1 double.1 matrixPaid scalarsPaid,?_⟩
  simp only [prepareWithLayout,BinaryHeavyPreparation.prepare,BinaryHeavyPreparation.build,
    buildWithLayout_value read sound fields soundFields,t,mask,double]

theorem prepareUsing_charge (read : MatrixBuilder) (sound : MatrixBuilder.Sound read) {n fee : ℕ} (D : Input n)
    (matrixPaid : ∀ {k : ℕ} (labels : Vector (Fin n) k), k ≤ n → (read D.adjacency labels).2 ≤ fee) :
    ∃ charge ≤ budgetWithMatrix n fee, prepareUsing read D=(BinaryHeavyPreparation.prepare D,charge) :=
  prepareWithLayout_charge read sound typedFields typedFields_sound D matrixPaid
    (fun labels fit => typedFields_paid D _ labels fit)

theorem prepare_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ budget n, prepare D=(BinaryHeavyPreparation.prepare D,fee) :=
  prepareUsing_charge MeasuredSurvivorMatrix.run (fun _ _ => rfl) D
    (fun labels fit => MeasuredSurvivorMatrix.run_paid D.adjacency labels fit)

theorem budgetWithLayout_mono {n m matrixFee matrixCap fieldsFee fieldsCap : ℕ}
    (size : n ≤ m) (matrix : matrixFee ≤ matrixCap) (fields : fieldsFee ≤ fieldsCap) :
    budgetWithLayout n matrixFee fieldsFee ≤ budgetWithLayout m matrixCap fieldsCap := by
  unfold budgetWithLayout
  have survivors := MeasuredSurvivorEnumeration.budget_mono size
  gcongr

theorem budgetWithLayout_eval (n matrixFee fieldsFee : Polynomial ℕ) (x : ℕ) :
    (budgetWithLayout n matrixFee fieldsFee).eval x=
      budgetWithLayout (n.eval x) (matrixFee.eval x) (fieldsFee.eval x) := by
  simp [budgetWithLayout,MeasuredSurvivorEnumeration.budget_eval]

theorem budgetWithMatrix_mono {n m fee cap : ℕ} (size : n ≤ m) (paid : fee ≤ cap) :
    budgetWithMatrix n fee ≤ budgetWithMatrix m cap := by
  unfold budgetWithMatrix budgetWithLayout fieldsBudget scalarBudget childCeiling BinaryVectorAccess.budget
  have survivors := MeasuredSurvivorEnumeration.budget_mono size
  gcongr

theorem budget_mono {n m : ℕ} (size : n ≤ m) : budget n ≤ budget m :=
  budgetWithMatrix_mono size (MeasuredSurvivorMatrix.budget_mono size)

theorem budgetWithMatrix_eval (n fee : Polynomial ℕ) (x : ℕ) :
    (budgetWithMatrix n fee).eval x=budgetWithMatrix (n.eval x) (fee.eval x) := by
  simp only [budgetWithMatrix,budgetWithLayout,fieldsBudget,scalarBudget,childCeiling,MeasuredSurvivorEnumeration.budget_eval,
    BinaryVectorAccess.budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat]

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,budgetWithMatrix_eval,MeasuredSurvivorMatrix.budget_eval]

end DirectedFlowCutGap.MeasuredHeavyResidual
