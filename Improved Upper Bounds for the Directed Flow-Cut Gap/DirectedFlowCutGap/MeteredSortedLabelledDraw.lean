import DirectedFlowCutGap.MeteredBlockList
import DirectedFlowCutGap.MeteredPreparedDraw
import DirectedFlowCutGap.MeteredSortedLabels
import DirectedFlowCutGap.MeteredLabels
import DirectedFlowCutGap.UsedArcBlocks

namespace DirectedFlowCutGap.MeteredSortedLabelledDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open RefinedSurplusBlocks (localCuts)
open LabelledSurplusDraw (block build)
open UniformShortBlocks (atPadded)
open UsedArcBlocks (ordered ordered_length_labels ordered_mem active)
open scoped NNRat

private theorem unused_accepts {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (i : Fin k) (unused : i ∉ active A label) :
    MeteredSortedLabels.accepts A w label i = true := by
  unfold MeteredSortedLabels.accepts
  simp only [UsedArcBlocks.absent_block A label i unused, UsedArcBlocks.empty_total A w,
    zero_lt_one, true_or, decide_true, Bool.true_or]

theorem active_accepts {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) :
    (List.finRange k).all (MeteredSortedLabels.accepts A w label) =
      (ordered A label).all (MeteredSortedLabels.accepts A w label) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro everyone i _
    exact everyone i (List.mem_finRange i)
  · intro reached i _
    by_cases present : i ∈ active A label
    · exact reached i ((ordered_mem A label i).mpr present)
    · exact unused_accepts A w label i present

open MeteredBlockList (collect collect_spec)

private def lists {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) :
    List (List (Finset (Edge n))) :=
  (ordered A label).map fun i => localCuts A w (block A label i)

private def prep {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k)
    (step : Fin k → Option (List (Finset (Edge n))) × Nat) :
    Option (List (List (Finset (Edge n)))) × Nat :=
  let consistent := MeteredLabels.run A label
  if consistent.1 then
    let blockList := collect step (ordered A label)
    (blockList.1, consistent.2+blockList.2+16*(n*n+1)^2+8)
  else (none,consistent.2+6)

private def prepBudgetWith (n k blockBudget : Nat) : Nat :=
  MeteredLabels.budget n k + k*(blockBudget+4)+16*(n*n+1)^2+11

private theorem prep_spec {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (step : Fin k → Option (List (Finset (Edge n))) × Nat) (blockBudget : Nat)
    (proof : ∀ i, (step i).1 =
      (if MeteredSortedLabels.accepts A w label i then some (localCuts A w (block A label i)) else none) ∧
      (step i).2 ≤ blockBudget) :
    (prep A label step).1 = (if LocalSpanDraw.checkSorted A w label then
      some (lists A w label) else none) ∧
    (prep A label step).2 ≤ prepBudgetWith n k blockBudget := by
  let consistent := MeteredLabels.run A label
  let accepts := MeteredSortedLabels.accepts A w label
  have checked := MeteredLabels.run_spec A label
  have output := collect_spec step (fun i => localCuts A w (block A label i))
    accepts blockBudget proof (ordered A label)
  have card : (ordered A label).length ≤ k := ordered_length_labels A label
  have paid := output.2
  have limit := paid.trans (Nat.add_le_add_right (Nat.mul_le_mul_right
    (blockBudget+4) card) 3)
  have same : LocalSpanDraw.checkSorted A w label = (consistent.1 && (ordered A label).all accepts) := by
    rw [checked.1]
    change (_ && (List.finRange k).all accepts) = _
    rw [active_accepts]
  rw [same]
  unfold prepBudgetWith
  change (if consistent.1 then ((collect step (ordered A label)).1,
    consistent.2+(collect step (ordered A label)).2+16*(n*n+1)^2+8) else (none, consistent.2+6)).1 = _ ∧
    (if consistent.1 then ((collect step (ordered A label)).1,
    consistent.2+(collect step (ordered A label)).2+16*(n*n+1)^2+8) else (none, consistent.2+6)).2 ≤ _
  have consistentPaid : consistent.2 ≤ MeteredLabels.budget n k := checked.2
  cases yes : consistent.1 with
  | false => simp only [Bool.false_eq_true,ite_false,Bool.false_and,true_and]; omega
  | true => simp only [ite_true,Bool.true_and,output.1,lists,eq_self,true_and]; omega

private def runWith {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) (step : Fin k → Option (List (Finset (Edge n))) × Nat) :
    Option (Draw n) × Nat :=
  MeteredPreparedDraw.run (prep A label step) trials tape

private def budgetWith (n k blockBudget trials : Nat) : Nat :=
  prepBudgetWith n k blockBudget+MeteredPreparedDraw.budget n trials

private theorem run_spec_with {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) (limited : k ≤ n)
    (step : Fin k → Option (List (Finset (Edge n))) × Nat) (blockBudget : Nat)
    (proof : ∀ i, (step i).1 =
      (if MeteredSortedLabels.accepts A w label i then some (localCuts A w (block A label i)) else none) ∧
      (step i).2 ≤ blockBudget) :
    (runWith A label trials tape step).1 = LocalSpanDraw.drawSorted A w label trials tape ∧
      (runWith A label trials tape step).2 ≤ budgetWith n k blockBudget trials := by
  have initial := prep_spec A w label step blockBudget proof
  obtain ⟨drawn, paid⟩ := MeteredPreparedDraw.run_spec (prep A label step)
    trials tape (LocalSpanDraw.checkSorted A w label) (lists A w label) (build A w label) initial.1 (by
      intro accepts
      have observed : (((RetainedTapeInput.allPairs n).all fun e =>
          !A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) &&
          ((List.finRange k).all (MeteredSortedLabels.accepts A w label))) = true := accepts
      rw [active_accepts] at observed
      rw [Bool.and_eq_true] at observed
      have all := observed.2
      refine ⟨by simpa only [lists,List.length_map] using (ordered_length_labels A label).trans limited, ?_, ?_⟩
      · intro row inside
        obtain ⟨i, reached, rfl⟩ := List.mem_map.mp inside
        have used := (ordered_mem A label i).mp reached
        obtain ⟨arc, _⟩ := (UsedArcBlocks.reached_iff A label i).mp used
        have npos : 0 < n := arc.1.isLt.pos
        exact MeteredSortedLabels.accepted_short A w label i npos
          (List.all_eq_true.mp all i reached)
      · intro i e
        rw [← UsedArcBlocks.build_eq A w label i]
        simp only [lists, List.mem_map, Finset.mem_biUnion]
        constructor
        · rintro ⟨owner,used,inside⟩
          exact ⟨_,⟨owner,(ordered_mem A label owner).mpr used,rfl⟩,inside⟩
        · rintro ⟨row,⟨owner,reached,rfl⟩,inside⟩
          exact ⟨owner,(ordered_mem A label owner).mp reached,inside⟩)
  exact ⟨drawn, paid.trans (Nat.add_le_add_right initial.2 _)⟩

def run {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) (positive : 1 ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Option (Draw n) × Nat :=
  runWith A label trials tape (fun i => MeteredSortedLabels.run A w label i positive fits)

def prepBudget (n k width : Nat) : Nat :=
  prepBudgetWith n k (MeteredSortedLabels.budget n width)

def budget (n k width trials : Nat) : Nat :=
  budgetWith n k (MeteredSortedLabels.budget n width) trials

theorem run_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) (limited : k ≤ n) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w label trials tape positive fits).1 = LocalSpanDraw.drawSorted A w label trials tape ∧
      (run A w label trials tape positive fits).2 ≤ budget n k width trials :=
  run_spec_with A w label trials tape limited _ _
    (fun i => MeteredSortedLabels.run_spec A w label i positive dimension fits)

def runChecked {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Option (Draw n) × Nat :=
  runWith A label trials tape (fun i => MeteredSortedLabels.runChecked A w label i fits)

def budgetChecked (n k width trials : Nat) : Nat :=
  budgetWith n k (MeteredSortedLabels.budgetChecked n width) trials

theorem run_checked_spec {n k width : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (trials : Nat) (tape : Bits) (limited : k ≤ n)
    (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runChecked A w label trials tape fits).1 = LocalSpanDraw.drawSorted A w label trials tape ∧
      (runChecked A w label trials tape fits).2 ≤ budgetChecked n k width trials :=
  run_spec_with A w label trials tape limited _ _
    (fun i => MeteredSortedLabels.run_checked_spec A w label i positive dimension fits)

end DirectedFlowCutGap.MeteredSortedLabelledDraw
