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

private def assemble {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n)
    (found : List (Survivor heavy) × ℕ) : Residual n × ℕ :=
  let k := found.1.length
  let tags : Vector (Survivor heavy) k := ⟨found.1.toArray,by simp [k]⟩
  let labels := tags.map Subtype.val
  let adj := MeasuredSurvivorMatrix.run D.adjacency labels
  let values := runWithChildWork (scalar D weights labels)
  ({ size := k, heavy := heavy, labels := labels,
     data := ⟨adj.1,values.1.1.map Prod.fst,values.1.1.map Prod.snd⟩,
     work := found.2+40*k^2+75*k+33*n+39 },
   adj.2+values.2+40*k+8)

def build {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) : Residual n × ℕ :=
  let found := MeasuredSurvivorEnumeration.run heavy
  let ready := assemble D heavy weights found.1
  (ready.1,found.2+ready.2)

theorem build_value {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (build D heavy weights).1=buildWith D heavy (fun i => weights[i.val]) := by
  unfold build
  dsimp only
  rw [MeasuredSurvivorEnumeration.run_value]
  simp only [assemble,buildWith,MeasuredSurvivorMatrix.run_value,runWithChildWork_value,scalar_value,
    Vector.map_ofFn,Function.comp_def]

def budget {R : Type*} [Semiring R] (n : R) : R :=
  MeasuredSurvivorEnumeration.budget n+(MeasuredSurvivorMatrix.budget n+childCeiling n 0 (scalarBudget n)+40*n+8)

theorem build_paid {n : ℕ} (D : Input n) (heavy : Vector Bool n) (weights : Vector Code n) :
    (build D heavy weights).2 ≤ budget n := by
  let found := MeasuredSurvivorEnumeration.run heavy
  let k := found.1.1.length
  let tags : Vector (Survivor heavy) k := ⟨found.1.1.toArray,by simp [k]⟩
  let labels := tags.map Subtype.val
  have fit : k ≤ n := by
    change (MeasuredSurvivorEnumeration.run heavy).1.1.length ≤ _
    rw [MeasuredSurvivorEnumeration.run_value]
    exact RetainedSurvivorEnumeration.labels_length_le heavy
  have kept := MeasuredSurvivorEnumeration.run_paid heavy
  have adj := MeasuredSurvivorMatrix.run_paid D.adjacency labels fit
  let callback := scalar D weights labels
  have fees (i : Fin k) : (callback i).1.2 ≤ 0 := by simp only [callback,scalar_value,le_rfl]
  have values := (runWithChildWork_paid callback fees (scalar_paid D weights labels fit)).trans (childBudget_le _ _ _)
  have larger : childCeiling k 0 (scalarBudget n) ≤ childCeiling n 0 (scalarBudget n) := by
    unfold childCeiling
    gcongr
  change found.2+((MeasuredSurvivorMatrix.run D.adjacency labels).2+(runWithChildWork callback).2+40*k+8) ≤ _
  exact Nat.add_le_add kept (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add adj (values.trans larger))
    (Nat.mul_le_mul_left 40 fit)) 8)

def prepare {n : ℕ} (D : Input n) : ((Residual n × ℕ) × ℕ) × ℕ :=
  let t := BinaryCubeThreshold.compute n
  let mask := batch fun i => BinaryRawRational.le t.threshold D.weights[i.val]
  let double := batch fun i => BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]
  let ready := build D mask.1 double.1
  (((ready.1,t.wordWork+ready.1.work+4),t.paid+(mask.2+double.2+6)+4),ready.2)

theorem prepare_charge {n : ℕ} (D : Input n) :
    ∃ fee ≤ budget n, prepare D=(BinaryHeavyPreparation.prepare D,fee) := by
  let t := BinaryCubeThreshold.compute n
  let mask := batch fun i => BinaryRawRational.le t.threshold D.weights[i.val]
  let double := batch fun i => BinaryRawRational.mul (Code.ofNat 2) D.weights[i.val]
  refine ⟨(build D mask.1 double.1).2,build_paid D mask.1 double.1,?_⟩
  simp only [prepare,BinaryHeavyPreparation.prepare,BinaryHeavyPreparation.build,build_value,t,mask,double]

theorem budget_mono {n m : ℕ} (size : n ≤ m) : budget n ≤ budget m := by
  unfold budget scalarBudget childCeiling BinaryVectorAccess.budget
  have survivors := MeasuredSurvivorEnumeration.budget_mono size
  have adjacency := MeasuredSurvivorMatrix.budget_mono size
  gcongr

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,scalarBudget,childCeiling,MeasuredSurvivorEnumeration.budget_eval,
    MeasuredSurvivorMatrix.budget_eval,BinaryVectorAccess.budget,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat]

end DirectedFlowCutGap.MeasuredHeavyResidual
