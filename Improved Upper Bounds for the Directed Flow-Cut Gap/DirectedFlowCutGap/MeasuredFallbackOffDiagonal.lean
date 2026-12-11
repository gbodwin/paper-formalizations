import DirectedFlowCutGap.FallbackMeasuredBankLayout
import DirectedFlowCutGap.BinaryArrayNestedStorage
import DirectedFlowCutGap.MeasuredDirectDemandMask
import DirectedFlowCutGap.RationalLooplessResidualBudget

/-! Build the off-diagonal adjacency with measured binary comparisons and
bank reads. Reuse the stored-grid table constructor for the output cells. -/
namespace DirectedFlowCutGap.MeasuredFallbackOffDiagonal

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalEdgeDecomposition (originalWeight modifiedWeight)
open RationalResidualBudgetEdgeFamily (heavy)
open MeasuredDirectDemandMask (labelEq labelEq_value labelEq_paid comparisonCap table table_cell tableBudget table_paid)

def offDiagonal {n : Nat} (A : Adjacency n) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => if s = t then false else A[s.val][t.val]

private def cell {n : Nat} (bank : List (List Bool)) (s t : Fin n) : Bool × Nat :=
  let same := labelEq s t
  if same.1 then (false,same.2+2)
  else
    let read := FallbackBitMatrixRead.readFin bank s t
    (read.1.getD false,same.2+read.2+4)

private theorem cell_value {n : Nat} (A : Adjacency n) (s t : Fin n) :
    (cell (FallbackBitMatrixRead.pack A) s t).1 = (offDiagonal A)[s.val][t.val] := by
  rw [show (offDiagonal A)[s.val][t.val] = (if s = t then false else A[s.val][t.val]) by
    simp only [offDiagonal,Vector.getElem_ofFn,Fin.eta]]
  simp only [cell,labelEq_value,FallbackBitMatrixRead.readFin_value,Option.getD_some,decide_eq_true_eq]
  split <;> rfl

def build {n : Nat} (A : Adjacency n) : Adjacency n × Nat :=
  let stored := FallbackMeasuredBankLayout.pack A
  let out := table (cell stored.1)
  (out.1,stored.2+out.2)

theorem build_value {n : Nat} (A : Adjacency n) : (build A).1 = offDiagonal A := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let s : Fin n := ⟨i,hi⟩
  let t : Fin n := ⟨j,hj⟩
  change (build A).1[s.val][t.val] = _
  simp only [build,FallbackMeasuredBankLayout.pack_spec,table_cell,cell_value]
  rfl

def budget (n width : Nat) : Nat :=
  FallbackMeasuredBankLayout.budget n n+
    tableBudget n (comparisonCap n+FallbackBitMatrixRead.finBudget n n width+4)

theorem build_paid {n width : Nat} (A : Adjacency n) (size : n.size ≤ width) :
    (build A).2 ≤ budget n width := by
  have each (s t : Fin n) :
      (cell (FallbackBitMatrixRead.pack A) s t).2 ≤ comparisonCap n+
        FallbackBitMatrixRead.finBudget n n width+4 := by
    have checked := labelEq_paid s t
    have read := FallbackBitMatrixRead.readFin_paid A s t size size
    unfold cell
    dsimp only
    split <;> dsimp only <;> omega
  unfold build budget
  rw [FallbackMeasuredBankLayout.pack_spec]
  exact Nat.add_le_add_left (table_paid _ each) _

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider := by
  have layout := FallbackMeasuredBankLayout.budget_mono vertices vertices
  have read := FallbackBitMatrixRead.finBudget_mono vertices vertices fit
  unfold budget tableBudget comparisonCap BinaryArrayBatch.childCeiling
  gcongr

theorem build_layout {n : Nat} (A : Adjacency n) :
    let code := BinaryArrayNestedStorage.gridSchedule n n
    BinaryArrayNestedStorage.Grid (build A).1 code ∧
      code.length ≤ (n+1)*BinaryArrayNestedStorage.copyBudget n ∧
        EncodedArrayStorage.fresh code ≤ (n+1)*BinaryArrayNestedStorage.cellBudget n := by
  let bank := (FallbackMeasuredBankLayout.pack A).1
  let read (s t : Fin n) := (((cell bank s t).1,0),(cell bank s t).2)
  let row (s : Fin n) := BinaryArrayBatch.runWithChildWork (read s)
  let entry (s : Fin n) := (((row s).1.1,0),(row s).2)
  have laid := BinaryArrayNestedStorage.grid_schedule entry
    (fun s => BinaryArrayBatch.runWithChildWork_storage (read s))
  exact ⟨laid,BinaryArrayNestedStorage.grid_bounds n⟩

private theorem arc_iff {n : Nat} (A : Adjacency n) (e : Edge n) :
    e ∈ arcSet (offDiagonal A) ↔ e ∈ arcSet A ∧ e.1 ≠ e.2 := by
  simp only [arcSet_value,mem_graphEdges]
  change (offDiagonal A)[e.1.val][e.2.val] = true ↔ A[e.1.val][e.2.val] = true ∧ e.1 ≠ e.2
  by_cases loop : e.1 = e.2 <;> simp [offDiagonal,loop]

private theorem modified_eq {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) (apart : e.1 ≠ e.2) :
    modifiedWeight (offDiagonal A) w e = modifiedWeight A w e := by
  simp only [modifiedWeight,originalWeight,offDiagonal,Vector.getElem_ofFn,Fin.eta,ite_eq_right apart]
  rfl

theorem heavy_value {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    heavy (offDiagonal A) w lower = (heavy A w lower).filter (fun e => e.1 ≠ e.2) := by
  ext e
  by_cases apart : e.1 ≠ e.2
  · simp only [heavy,Finset.mem_filter,arc_iff,modified_eq A w e apart]
    tauto
  · simp only [heavy,Finset.mem_filter,arc_iff,apart,and_false,false_and]

theorem residual_value {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    RationalResidualBudgetEdgeFamily.residualTotal (offDiagonal A) w lower =
      RationalLooplessResidualBudget.residualTotal A w lower := by
  have exactSet : arcSet (offDiagonal A) \ heavy (offDiagonal A) w lower =
      (arcSet A \ heavy A w lower).filter (fun e => e.1 ≠ e.2) := by
    ext e
    simp only [Finset.mem_sdiff,Finset.mem_filter,arc_iff,heavy_value]
    tauto
  simp only [RationalResidualBudgetEdgeFamily.residualTotal,RationalLooplessResidualBudget.residualTotal,exactSet]
  exact Finset.sum_congr rfl fun e member => modified_eq A w e (Finset.mem_filter.mp member).2

end DirectedFlowCutGap.MeasuredFallbackOffDiagonal
