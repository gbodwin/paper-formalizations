import DirectedFlowCutGap.BinaryVectorAccess
import DirectedFlowCutGap.BinaryLargestQuota
import DirectedFlowCutGap.MeasuredUnitBudgetPreparation

/-! Gather the actual unreserved arc fields through checked binary indices,
preserving ambient pair order and charging each reached read. -/
namespace DirectedFlowCutGap.CheckedQuotaArcReads

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open BinaryLargestQuota (Entry)
open BinaryVectorAccess (readMatrix)

private def collect {n width : Nat} (A mask : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    List (Edge n) → List (Entry width) × Nat
  | [] => ([], 3)
  | e :: tail =>
    let present := readMatrix A e.1 e.2
    let mandatory := readMatrix mask e.1 e.2
    let later := collect A mask w fit tail
    if present.1 && !mandatory.1 then
      let weight := readMatrix w e.1 e.2
      let certified : StoredBounded weight.1 width :=
        (BinaryVectorAccess.readMatrix_value w e.1 e.2).symm ▸ fit e
      (⟨weight.1, certified⟩ :: later.1, present.2+mandatory.2+weight.2+later.2+9)
    else (later.1,present.2+mandatory.2+later.2+6)

private theorem collect_spec {n width : Nat} (A mask : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (words : n.size ≤ width) (items : List (Edge n)) :
    let rest := collect A mask w fit items
    rest.1 = ((items.filter fun e => A[e.1.val][e.2.val] && !mask[e.1.val][e.2.val]).map
      fun e => ⟨w[e.1.val][e.2.val], fit e⟩) ∧
    rest.2 ≤ items.length*(6*BinaryVectorAccess.budget width+9)+3 := by
  induction items with
  | nil => simp [collect]
  | cons e items ih =>
    let present := readMatrix A e.1 e.2
    let mandatory := readMatrix mask e.1 e.2
    let weight := readMatrix w e.1 e.2
    let later := collect A mask w fit items
    have ap : present.2 ≤ 2*BinaryVectorAccess.budget width :=
      BinaryVectorAccess.readMatrix_paid A e.1 e.2 words words
    have mp : mandatory.2 ≤ 2*BinaryVectorAccess.budget width :=
      BinaryVectorAccess.readMatrix_paid mask e.1 e.2 words words
    have wp : weight.2 ≤ 2*BinaryVectorAccess.budget width :=
      BinaryVectorAccess.readMatrix_paid w e.1 e.2 words words
    have lp : later.2 ≤ items.length*(6*BinaryVectorAccess.budget width+9)+3 := ih.2
    have same : (present.1 && !mandatory.1) = (A[e.1.val][e.2.val] && !mask[e.1.val][e.2.val]) := by
      simp [present,mandatory]
    dsimp only at ih
    unfold collect
    dsimp only
    let chosen : List (Entry width) × Nat := if present.1 && !mandatory.1 then
      (⟨weight.1, (BinaryVectorAccess.readMatrix_value w e.1 e.2).symm ▸ fit e⟩ :: later.1,
        present.2 + mandatory.2 + weight.2 + later.2 + 9)
      else (later.1, present.2 + mandatory.2 + later.2 + 6)
    change chosen.1 = _ ∧ chosen.2 ≤ _
    dsimp only [chosen]
    simp only [same, List.filter_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · constructor
      · simp only [List.map_cons, later, ih.1, weight, BinaryVectorAccess.readMatrix_value]
      · change present.2+mandatory.2+weight.2+later.2+9 ≤ _
        omega
    · constructor
      · exact ih.1
      · change present.2+mandatory.2+later.2+6 ≤ _
        omega

def run {n width : Nat} (A mask : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : List (Entry width) × Nat :=
  collect A mask w fit (RetainedTapeInput.allPairs n)

def budget (n width : Nat) : Nat := n*n*(6*BinaryVectorAccess.budget width+9)+3

theorem run_spec {n width : Nat} (A mask : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) (words : n.size ≤ width) :
    (run A mask w fit).1 = (((RetainedTapeInput.allPairs n).filter
      fun e => A[e.1.val][e.2.val] && !mask[e.1.val][e.2.val]).map
      fun e => ⟨w[e.1.val][e.2.val], fit e⟩) ∧
    (run A mask w fit).2 ≤ budget n width := by
  have spec := collect_spec A mask w fit words (RetainedTapeInput.allPairs n)
  refine ⟨spec.1, ?_⟩
  have len : (RetainedTapeInput.allPairs n).length = n*n := by simp [RetainedTapeInput.allPairs]
  simpa only [run,budget,len] using spec.2

end DirectedFlowCutGap.CheckedQuotaArcReads
