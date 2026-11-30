import DirectedFlowCutGap.MeasuredSurvivorEnumeration
import DirectedFlowCutGap.MeasuredSurvivorMatrix
import DirectedFlowCutGap.BinaryPortLabel
import DirectedFlowCutGap.EncodedUnitCostPreparation

/-! Materialize the original reduction using the checked survivor order,
closed induced adjacency and measured reads of the retained scalar fields. -/
namespace DirectedFlowCutGap.MeasuredSurvivorPreparation

open RawNonnegativeRational (Code)
open EncodedUnitCostReplication (Input)
open EncodedUnitCostPreparation (Prepared buildFromMatrix portWork)
open EncodedPortPreparation (Port decodePort preparedCostCode)
open RetainedSurvivorEnumeration (Survivor)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)

def portWeight {n : ℕ} (weights : Vector Code n) : Port n → Code
  | .inl v => weights[v.val]
  | .inr _ => Code.zero

private def scalar {n k : ℕ} (bounds : BinaryPortLabel.Bounds n) (D : Input n)
    (weights : Vector Code n) (ports : Vector (Fin (3*n)) k) (i : Fin k) :
    ((Code × Code) × ℕ) × ℕ :=
  let label := BinaryVectorAccess.read ports i
  let kind := BinaryPortLabel.decode bounds label.1
  match kind.1 with
  | .inl v =>
    let weight := BinaryVectorAccess.read weights v
    let price := BinaryVectorAccess.read D.costs v
    (((weight.1,price.1),0),label.2+kind.2+weight.2+price.2+4)
  | .inr _ => (((Code.zero,Code.zero),0),label.2+kind.2+4)

private theorem scalar_value {n k : ℕ} (bounds : BinaryPortLabel.Bounds n) (D : Input n)
    (weights : Vector Code n) (ports : Vector (Fin (3*n)) k) (i : Fin k) :
    (scalar bounds D weights ports i).1=
      ((portWeight weights (decodePort ports[i.val]),preparedCostCode D (decodePort ports[i.val])),0) := by
  simp only [scalar,BinaryPortLabel.decode_value_eq,BinaryVectorAccess.read_value]
  cases decodePort ports[i.val] <;> rfl

private def scalarBudget {R : Type*} [Semiring R] (n : R) : R :=
  3*BinaryVectorAccess.budget (3*n)+BinaryPortLabel.decodeBudget n+4

private theorem scalar_paid {n k : ℕ} (D : Input n) (weights : Vector Code n)
    (ports : Vector (Fin (3*n)) k) (fit : k ≤ 3*n) (i : Fin k) :
    (scalar (BinaryPortLabel.prepare n).1 D weights ports i).2 ≤ scalarBudget n := by
  let bounds := (BinaryPortLabel.prepare n).1
  let label := BinaryVectorAccess.read ports i
  let kind := BinaryPortLabel.decode bounds label.1
  have labelPaid : label.2 ≤ BinaryVectorAccess.budget (3*n) :=
    BinaryVectorAccess.read_paid ports i ((BinaryNaturalOperations.size_le_self k).trans fit)
  have boundsFit := BinaryPortLabel.prepare_fits n
  have kindPaid : kind.2 ≤ BinaryPortLabel.decodeBudget n :=
    BinaryPortLabel.decode_paid bounds label.1 boundsFit.1 boundsFit.2
  have width : n.size ≤ 3*n := (BinaryNaturalOperations.size_le_self n).trans (by omega)
  unfold scalar
  dsimp only
  change (match kind.1 with
    | .inl v => (((_,_),0),label.2+kind.2+(BinaryVectorAccess.read weights v).2+
        (BinaryVectorAccess.read D.costs v).2+4)
    | .inr _ => (((Code.zero,Code.zero),0),label.2+kind.2+4)).2 ≤ _
  unfold scalarBudget
  split
  · rename_i v reached
    have weightPaid := BinaryVectorAccess.read_paid weights v width
    have pricePaid := BinaryVectorAccess.read_paid D.costs v width
    dsimp only
    omega
  · dsimp only
    omega

private def assemble (buildMatrix : MeasuredSurvivorMatrix.Builder)
    {n : ℕ} (D : Input n) (P : EncodedShortcutReachability.Input (3*n))
    (weights : Vector Code n) (matrix : EncodedShortcutReachability.Input.Matrix (3*n))
    (found : List (Survivor P.removed) × ℕ) : Prepared n × ℕ :=
  let k := found.1.length
  let tags : Vector (Survivor P.removed) k := ⟨found.1.toArray,by simp [k]⟩
  let ports := tags.map Subtype.val
  let adj := buildMatrix matrix.adjacency ports
  let bounds := BinaryPortLabel.prepare n
  let values := runWithChildWork (scalar bounds.1 D weights ports)
  ({ size := k, ports := ports,
     data := ⟨adj.1,values.1.1.map Prod.fst,values.1.1.map Prod.snd⟩,
     work := portWork n+matrix.work+found.2+10*(3*n)+40*k^2+100*k+30 },
   adj.2+bounds.2+values.2+40*k+8)

def buildUsing (buildMatrix : MeasuredSurvivorMatrix.Builder)
    {n : ℕ} (D : Input n) (P : EncodedShortcutReachability.Input (3*n))
    (weights : Vector Code n) (matrix : EncodedShortcutReachability.Input.Matrix (3*n)) : Prepared n × ℕ :=
  let found := MeasuredSurvivorEnumeration.run P.removed
  let ready := assemble buildMatrix D P weights matrix found.1
  (ready.1,found.2+ready.2)

theorem buildUsing_value (buildMatrix : MeasuredSurvivorMatrix.Builder)
    (sound : MeasuredSurvivorMatrix.Builder.Sound buildMatrix)
    {n : ℕ} (D : Input n) (P : EncodedShortcutReachability.Input (3*n))
    (weights : Vector Code n) (matrix : EncodedShortcutReachability.Input.Matrix (3*n)) :
    (buildUsing buildMatrix D P weights matrix).1=buildFromMatrix D P (portWeight weights) matrix := by
  unfold MeasuredSurvivorMatrix.Builder.Sound at sound
  unfold buildUsing
  dsimp only
  rw [MeasuredSurvivorEnumeration.run_value]
  simp only [assemble,buildFromMatrix,sound,MeasuredSurvivorMatrix.run_value,runWithChildWork_value,scalar_value,
    Vector.map_ofFn,Function.comp_def]

def budgetWithMatrix {R : Type*} [Semiring R] (n adjacency : R) : R :=
  MeasuredSurvivorEnumeration.budget (3*n)+(adjacency+
    BinaryPortLabel.prepareBudget n+childCeiling (3*n) 0 (scalarBudget n)+40*(3*n)+8)

theorem buildUsing_paid (buildMatrix : MeasuredSurvivorMatrix.Builder) {n bound : ℕ}
    (D : Input n) (P : EncodedShortcutReachability.Input (3*n))
    (weights : Vector Code n) (matrix : EncodedShortcutReachability.Input.Matrix (3*n))
    (matrixPaid : ∀ {k : ℕ} (ports : Vector (Fin (3*n)) k), k ≤ 3*n →
      (buildMatrix matrix.adjacency ports).2 ≤ bound) :
    (buildUsing buildMatrix D P weights matrix).2 ≤ budgetWithMatrix n bound := by
  let found := MeasuredSurvivorEnumeration.run P.removed
  let k := found.1.1.length
  let tags : Vector (Survivor P.removed) k := ⟨found.1.1.toArray,by simp [k]⟩
  let ports := tags.map Subtype.val
  have fit : k ≤ 3*n := by
    change (MeasuredSurvivorEnumeration.run P.removed).1.1.length ≤ _
    rw [MeasuredSurvivorEnumeration.run_value]
    exact RetainedSurvivorEnumeration.labels_length_le P.removed
  have kept := MeasuredSurvivorEnumeration.run_paid P.removed
  have adj := matrixPaid ports fit
  have labels := BinaryPortLabel.prepare_paid n
  let callback := scalar (BinaryPortLabel.prepare n).1 D weights ports
  have fees (i : Fin k) : (callback i).1.2 ≤ 0 := by simp only [callback,scalar_value,le_refl]
  have values := (runWithChildWork_paid callback fees (scalar_paid D weights ports fit)).trans (childBudget_le _ _ _)
  have larger : childCeiling k 0 (scalarBudget n) ≤ childCeiling (3*n) 0 (scalarBudget n) := by
    unfold childCeiling
    gcongr
  change found.2+((buildMatrix matrix.adjacency ports).2+(BinaryPortLabel.prepare n).2+
    (runWithChildWork callback).2+40*k+8) ≤ _
  unfold budgetWithMatrix
  exact Nat.add_le_add kept (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add adj labels)
    (values.trans larger)) (Nat.mul_le_mul_left 40 fit)) 8)

theorem budgetWithMatrix_mono {n m a b : ℕ} (fit : n ≤ m) (adjacency : a ≤ b) :
    budgetWithMatrix n a ≤ budgetWithMatrix m b := by
  unfold budgetWithMatrix scalarBudget childCeiling BinaryPortLabel.prepareBudget BinaryPortLabel.decodeBudget
    BinaryVectorAccess.budget
  dsimp only
  have survivors := MeasuredSurvivorEnumeration.budget_mono (Nat.mul_le_mul_left 3 fit)
  gcongr

theorem budgetWithMatrix_eval (n adjacency : Polynomial ℕ) (x : ℕ) :
    (budgetWithMatrix n adjacency).eval x=budgetWithMatrix (n.eval x) (adjacency.eval x) := by
  simp only [budgetWithMatrix,scalarBudget,childCeiling,MeasuredSurvivorEnumeration.budget_eval,
    BinaryPortLabel.prepareBudget,BinaryPortLabel.decodeBudget,
    BinaryVectorAccess.budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat]

def build {n : ℕ} (D : Input n) (P : EncodedShortcutReachability.Input (3*n))
    (weights : Vector Code n) (matrix : EncodedShortcutReachability.Input.Matrix (3*n)) : Prepared n × ℕ :=
  buildUsing MeasuredSurvivorMatrix.run D P weights matrix

theorem build_value {n : ℕ} (D : Input n) (P : EncodedShortcutReachability.Input (3*n))
    (weights : Vector Code n) (matrix : EncodedShortcutReachability.Input.Matrix (3*n)) :
    (build D P weights matrix).1=buildFromMatrix D P (portWeight weights) matrix :=
  buildUsing_value MeasuredSurvivorMatrix.run MeasuredSurvivorMatrix.run_sound D P weights matrix

def budget {R : Type*} [Semiring R] (n : R) : R :=
  budgetWithMatrix n (MeasuredSurvivorMatrix.budget (3*n))

theorem build_paid {n : ℕ} (D : Input n) (P : EncodedShortcutReachability.Input (3*n))
    (weights : Vector Code n) (matrix : EncodedShortcutReachability.Input.Matrix (3*n)) :
    (build D P weights matrix).2 ≤ budget n :=
  buildUsing_paid MeasuredSurvivorMatrix.run D P weights matrix
    (fun ports fit => MeasuredSurvivorMatrix.run_paid matrix.adjacency ports fit)

theorem budget_mono {n m : ℕ} (fit : n ≤ m) : budget n ≤ budget m :=
  budgetWithMatrix_mono fit (MeasuredSurvivorMatrix.budget_mono (Nat.mul_le_mul_left 3 fit))

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,budgetWithMatrix_eval,MeasuredSurvivorMatrix.budget_eval,Polynomial.eval_mul,
    Polynomial.eval_ofNat]

end DirectedFlowCutGap.MeasuredSurvivorPreparation
