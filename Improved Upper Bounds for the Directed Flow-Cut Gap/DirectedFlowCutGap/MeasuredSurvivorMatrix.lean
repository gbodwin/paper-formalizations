import DirectedFlowCutGap.ClosedBooleanMatrix
import DirectedFlowCutGap.BinaryArrayBatch
import DirectedFlowCutGap.BinaryVectorAccess
import DirectedFlowCutGap.BinaryNaturalOperations

/-! Read the induced adjacency of the surviving ports from one closed source
matrix and the actual ordered label vector. -/
namespace DirectedFlowCutGap.MeasuredSurvivorMatrix

open RetainedGridState (PairFlags)
open EncodedSequenceAccess (Value)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)

private def cell {m k : ℕ} (matrix : Value) (labels : Vector (Fin m) k) (source : Fin m) (j : Fin k) :
    (Bool × ℕ) × ℕ :=
  let target := BinaryVectorAccess.read labels j
  let found := ClosedBooleanMatrix.read matrix source target.1
  ((found.1,0),target.2+found.2+2)

private def row {m k : ℕ} (matrix : Value) (labels : Vector (Fin m) k) (i : Fin k) :
    (Vector Bool k × ℕ) × ℕ :=
  let source := BinaryVectorAccess.read labels i
  let cells := runWithChildWork (cell matrix labels source.1)
  ((cells.1.1,0),source.2+cells.2+2)

def run {m k : ℕ} (matrix : PairFlags m) (labels : Vector (Fin m) k) : PairFlags k × ℕ :=
  let source := ClosedBooleanMatrix.encode matrix
  let rows := runWithChildWork (row source.1 labels)
  (rows.1.1,source.2+rows.2+3)

theorem run_value {m k : ℕ} (matrix : PairFlags m) (labels : Vector (Fin m) k) :
    (run matrix labels).1=Vector.ofFn (fun i : Fin k =>
      Vector.ofFn (fun j : Fin k => matrix[labels[i.val].val][labels[j.val].val])) := by
  simp only [run,runWithChildWork_value,row,cell,BinaryVectorAccess.read_value,ClosedBooleanMatrix.read_value]

abbrev Builder := ∀ {m k : ℕ}, PairFlags m → Vector (Fin m) k → PairFlags k × ℕ

def Builder.Sound (build : Builder) : Prop :=
  ∀ {m k : ℕ} (matrix : PairFlags m) (labels : Vector (Fin m) k),
    (build matrix labels).1=(run matrix labels).1

theorem run_sound : Builder.Sound run := fun _ _ => rfl

private def cellBudget {R : Type*} [Semiring R] (m : R) : R :=
  BinaryVectorAccess.budget m+ClosedBooleanMatrix.readBudget m+2

private def rowBudget {R : Type*} [Semiring R] (m : R) : R :=
  BinaryVectorAccess.budget m+childCeiling m 0 (cellBudget m)+2

def budget {R : Type*} [Semiring R] (m : R) : R :=
  ClosedBooleanMatrix.encodeBudget m+childCeiling m 0 (rowBudget m)+3

private theorem fixed_batch_mono {m k cap : ℕ} (fit : k ≤ m) :
    childCeiling k 0 cap ≤ childCeiling m 0 cap := by
  unfold childCeiling
  gcongr

theorem run_paid_of_dimensions {m k B : ℕ} (matrix : PairFlags m) (labels : Vector (Fin m) k)
    (sourceFit : m ≤ B) (fit : k ≤ B) : (run matrix labels).2 ≤ budget B := by
  let stored := (ClosedBooleanMatrix.encode matrix).1
  have width := (BinaryNaturalOperations.size_le_self k).trans fit
  have storedPaid := (ClosedBooleanMatrix.encode_paid matrix).trans
    (show ClosedBooleanMatrix.encodeBudget m ≤ ClosedBooleanMatrix.encodeBudget B by
      unfold ClosedBooleanMatrix.encodeBudget
      gcongr)
  have lookup := show ClosedBooleanMatrix.readBudget m ≤ ClosedBooleanMatrix.readBudget B by
    unfold ClosedBooleanMatrix.readBudget
    gcongr
  have cells (source : Fin m) (j : Fin k) : (cell stored labels source j).2 ≤ cellBudget B := by
    let target := BinaryVectorAccess.read labels j
    have named := BinaryVectorAccess.read_paid labels j width
    have bit := (ClosedBooleanMatrix.read_paid matrix source target.1).trans lookup
    change target.2+(ClosedBooleanMatrix.read stored source target.1).2+2 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add named bit) 2
  have rows (i : Fin k) : (row stored labels i).2 ≤ rowBudget B := by
    let source := BinaryVectorAccess.read labels i
    have named := BinaryVectorAccess.read_paid labels i width
    have filled := ((runWithChildWork_paid (cell stored labels source.1)
      (fun _ => le_rfl) (cells source.1)).trans (childBudget_le _ _ _)).trans (fixed_batch_mono fit)
    change source.2+(runWithChildWork (cell stored labels source.1)).2+2 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add named filled) 2
  have filled := ((runWithChildWork_paid (row stored labels)
    (fun _ => le_rfl) rows).trans (childBudget_le _ _ _)).trans (fixed_batch_mono fit)
  exact Nat.add_le_add_right (Nat.add_le_add storedPaid filled) 3

theorem run_paid {m k : ℕ} (matrix : PairFlags m) (labels : Vector (Fin m) k) (fit : k ≤ m) :
    (run matrix labels).2 ≤ budget m := run_paid_of_dimensions matrix labels le_rfl fit

theorem budget_mono {m k : ℕ} (fit : m ≤ k) : budget m ≤ budget k := by
  unfold budget rowBudget cellBudget childCeiling ClosedBooleanMatrix.encodeBudget ClosedBooleanMatrix.readBudget
    BinaryVectorAccess.budget
  gcongr

theorem budget_eval (m : Polynomial ℕ) (x : ℕ) : (budget m).eval x=budget (m.eval x) := by
  simp only [budget,rowBudget,cellBudget,childCeiling,ClosedBooleanMatrix.encodeBudget_eval,
    ClosedBooleanMatrix.readBudget_eval,BinaryVectorAccess.budget,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat]

end DirectedFlowCutGap.MeasuredSurvivorMatrix
