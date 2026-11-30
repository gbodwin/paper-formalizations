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

private def assemble (read : MatrixBuilder) {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n)
    (found : List (Survivor heavy) × ℕ) : Residual n × ℕ :=
  let k := found.1.length
  let tags : Vector (Survivor heavy) k := ⟨found.1.toArray,by simp [k]⟩
  let labels := tags.map Subtype.val
  let adj := read D.adjacency labels
  let values := runWithChildWork (scalar D weights labels)
  ({ size := k, heavy := heavy, labels := labels,
     data := ⟨adj.1,values.1.1.map Prod.fst,values.1.1.map Prod.snd⟩,
     work := found.2+40*k^2+75*k+33*n+39 },
   adj.2+values.2+40*k+8)

def buildUsing (read : MatrixBuilder) {n : ℕ} (D : Input n) (heavy : Vector Bool n)
    (weights : Vector Code n) : Residual n × ℕ :=
  let found := MeasuredSurvivorEnumeration.run heavy
  let ready := assemble read D heavy weights found.1
  (ready.1,found.2+ready.2)

def build {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) : Residual n × ℕ :=
  buildUsing MeasuredSurvivorMatrix.run D heavy weights

theorem buildUsing_value (read : MatrixBuilder) (sound : MatrixBuilder.Sound read) {n : ℕ}
    (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (buildUsing read D heavy weights).1=buildWith D heavy (fun i => weights[i.val]) := by
  have adjacency {k : ℕ} (labels : Vector (Fin n) k) :
      (read D.adjacency labels).1=(Vector.ofFn fun i => Vector.ofFn fun j =>
        D.adjacency[labels[i.val].val][labels[j.val].val]) :=
    (sound D.adjacency labels).trans (MeasuredSurvivorMatrix.run_value D.adjacency labels)
  unfold buildUsing
  dsimp only
  rw [MeasuredSurvivorEnumeration.run_value]
  simp only [assemble,buildWith,adjacency,runWithChildWork_value,scalar_value,
    Vector.map_ofFn,Function.comp_def]

theorem build_value {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (build D heavy weights).1=buildWith D heavy (fun i => weights[i.val]) :=
  buildUsing_value MeasuredSurvivorMatrix.run (fun _ _ => rfl) D heavy weights

def budgetWithMatrix {R : Type*} [Semiring R] (n matrixFee : R) : R :=
  MeasuredSurvivorEnumeration.budget n+(matrixFee+childCeiling n 0 (scalarBudget n)+40*n+8)

def budget {R : Type*} [Semiring R] (n : R) : R := budgetWithMatrix n (MeasuredSurvivorMatrix.budget n)

theorem buildUsing_paid (read : MatrixBuilder) {n fee : ℕ} (D : Input n) (heavy : Vector Bool n)
    (weights : Vector Code n)
    (matrixPaid : ∀ {k : ℕ} (labels : Vector (Fin n) k), k ≤ n → (read D.adjacency labels).2 ≤ fee) :
    (buildUsing read D heavy weights).2 ≤ budgetWithMatrix n fee := by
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
  let callback := scalar D weights labels
  have fees (i : Fin k) : (callback i).1.2 ≤ 0 := by simp only [callback,scalar_value,le_rfl]
  have values := (runWithChildWork_paid callback fees (scalar_paid D weights labels fit)).trans (childBudget_le _ _ _)
  have larger : childCeiling k 0 (scalarBudget n) ≤ childCeiling n 0 (scalarBudget n) := by
    unfold childCeiling
    gcongr
  change found.2+((read D.adjacency labels).2+(runWithChildWork callback).2+40*k+8) ≤ _
  exact Nat.add_le_add kept (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add adj (values.trans larger))
    (Nat.mul_le_mul_left 40 fit)) 8)

theorem build_paid {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (build D heavy weights).2 ≤ budget n :=
  buildUsing_paid MeasuredSurvivorMatrix.run D heavy weights (fun labels fit => MeasuredSurvivorMatrix.run_paid D.adjacency labels fit)

def prepareUsing (read : MatrixBuilder) {n : ℕ} (D : Input n) : ((Residual n × ℕ) × ℕ) × ℕ :=
  let t := BinaryCubeThreshold.compute n
  let mask := batch fun i => BinaryRawRational.le t.threshold D.weights[i.val]
  let double := batch fun i => BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]
  let ready := buildUsing read D mask.1 double.1
  (((ready.1,t.wordWork+ready.1.work+4),t.paid+(mask.2+double.2+6)+4),ready.2)

def prepare {n : ℕ} (D : Input n) : ((Residual n × ℕ) × ℕ) × ℕ :=
  prepareUsing MeasuredSurvivorMatrix.run D

theorem prepareUsing_charge (read : MatrixBuilder) (sound : MatrixBuilder.Sound read) {n fee : ℕ} (D : Input n)
    (matrixPaid : ∀ {k : ℕ} (labels : Vector (Fin n) k), k ≤ n → (read D.adjacency labels).2 ≤ fee) :
    ∃ charge ≤ budgetWithMatrix n fee, prepareUsing read D=(BinaryHeavyPreparation.prepare D,charge) := by
  let t := BinaryCubeThreshold.compute n
  let mask := batch fun i => BinaryRawRational.le t.threshold D.weights[i.val]
  let double := batch fun i => BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]
  refine ⟨(buildUsing read D mask.1 double.1).2,buildUsing_paid read D mask.1 double.1 matrixPaid,?_⟩
  simp only [prepareUsing,BinaryHeavyPreparation.prepare,BinaryHeavyPreparation.build,buildUsing_value read sound,t,mask,double]

theorem prepare_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ budget n, prepare D=(BinaryHeavyPreparation.prepare D,fee) :=
  prepareUsing_charge MeasuredSurvivorMatrix.run (fun _ _ => rfl) D
    (fun labels fit => MeasuredSurvivorMatrix.run_paid D.adjacency labels fit)

theorem budgetWithMatrix_mono {n m fee cap : ℕ} (size : n ≤ m) (paid : fee ≤ cap) :
    budgetWithMatrix n fee ≤ budgetWithMatrix m cap := by
  unfold budgetWithMatrix scalarBudget childCeiling BinaryVectorAccess.budget
  have survivors := MeasuredSurvivorEnumeration.budget_mono size
  gcongr

theorem budget_mono {n m : ℕ} (size : n ≤ m) : budget n ≤ budget m :=
  budgetWithMatrix_mono size (MeasuredSurvivorMatrix.budget_mono size)

theorem budgetWithMatrix_eval (n fee : Polynomial ℕ) (x : ℕ) :
    (budgetWithMatrix n fee).eval x=budgetWithMatrix (n.eval x) (fee.eval x) := by
  simp only [budgetWithMatrix,scalarBudget,childCeiling,MeasuredSurvivorEnumeration.budget_eval,
    BinaryVectorAccess.budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat]

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,budgetWithMatrix_eval,MeasuredSurvivorMatrix.budget_eval]

end DirectedFlowCutGap.MeasuredHeavyResidual
