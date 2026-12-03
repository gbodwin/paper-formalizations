import DirectedFlowCutGap.MeteredLabelledBlocks
import DirectedFlowCutGap.MeasuredSortedBlock
import DirectedFlowCutGap.LocalSpanDraw

/-! Keep the earlier measured preparation on old inputs and try the new
binary guard on the reached fallback. -/
namespace DirectedFlowCutGap.MeteredSortedLabels

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open LabelledSurplusDraw (block)
open LabelledLocalSpan (members)
open RefinedSurplusBlocks (restrict localCuts)
open SurplusExcessWire (Accepted)

def accepts {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) (i : Fin k) : Bool :=
  let B := restrict A (block A label i)
  decide (originalTotal B w < 1 ∨ Accepted B w) ||
    decide (SortedSurplusGuard.admits B w (members label i).card)

private def runWith {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) (i : Fin k)
    (sorted : Unit → Option (List (Finset (Edge n))) × Nat) :
    Option (List (Finset (Edge n))) × Nat :=
  let earlier := MeteredLabelledBlocks.run A w label i
  match earlier.1 with
  | some cuts => (some cuts,earlier.2+4)
  | none =>
    let reached := sorted ()
    (reached.1,earlier.2+reached.2+6)

private def budgetWith (n width sortedBudget : Nat) : Nat :=
  MeteredLabelledBlocks.budget n width + sortedBudget + 6

private theorem run_spec_with {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) (i : Fin k)
    (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (prepare : Unit → Option (List (Finset (Edge n))) × Nat) (sortedBudget : Nat)
    (extension :
      let B := restrict A (block A label i)
      (prepare ()).1 = (if SortedSurplusGuard.admits B w (members label i).card then
        some (NormalizedSurplusQuota.cuts B w) else none) ∧
      (prepare ()).2 ≤ sortedBudget) :
    (runWith A w label i prepare).1 =
      (if accepts A w label i then some (localCuts A w (block A label i)) else none) ∧
    (runWith A w label i prepare).2 ≤ budgetWith n width sortedBudget := by
  let S := block A label i
  let B := restrict A S
  let earlier := MeteredLabelledBlocks.run A w label i
  let sorted := prepare ()
  have base := MeteredLabelledBlocks.run_spec A w label i positive dimension fits
  have oldFee := base.2
  have newFee := extension.2
  change earlier.2 ≤ _ at oldFee
  change sorted.2 ≤ _ at newFee
  have sortedValue : sorted.1 = (if SortedSurplusGuard.admits B w (members label i).card then
      some (NormalizedSurplusQuota.cuts B w) else none) := extension.1
  have oldValue : earlier.1 = (if originalTotal B w < 1 ∨ Accepted B w then
      some (localCuts A w S) else none) := base.1
  change (match earlier.1 with
    | some cuts => (some cuts, earlier.2+4)
    | none => (sorted.1, earlier.2+sorted.2+6)).1 = _ ∧
    (match earlier.1 with
    | some cuts => (some cuts, earlier.2+4)
    | none => (sorted.1, earlier.2+sorted.2+6)).2 ≤ _
  unfold budgetWith
  change _ = (if decide (originalTotal B w < 1 ∨ Accepted B w) ||
    decide (SortedSurplusGuard.admits B w (members label i).card) then some (localCuts A w S) else none) ∧ _
  rw [oldValue]
  by_cases old : originalTotal B w < 1 ∨ Accepted B w
  · simp only [ite_eq_left old, decide_eq_true old, Bool.true_or, ite_true]
    exact ⟨trivial,by omega⟩
  · simp only [ite_eq_right old, (decide_eq_false_iff_not.mpr old), Bool.false_or, decide_eq_true_eq]
    have above : ¬ originalTotal B w < 1 := fun small => old (Or.inl small)
    have cut : localCuts A w S = NormalizedSurplusQuota.cuts B w := by
      change (if originalTotal B w < 1 then [∅] else NormalizedSurplusQuota.cuts B w) = _
      rw [ite_eq_right above]
    exact ⟨by rw [cut, sortedValue],by omega⟩

def run {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) (i : Fin k)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (List (Finset (Edge n))) × Nat :=
  runWith A w label i (fun () => MeasuredSortedBlock.prepare A w label i positive fits)

def budget (n width : Nat) : Nat := budgetWith n width (MeasuredSortedBlock.budget n width)

theorem run_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) (i : Fin k)
    (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w label i positive fits).1 =
      (if accepts A w label i then some (localCuts A w (block A label i)) else none) ∧
    (run A w label i positive fits).2 ≤ budget n width :=
  run_spec_with A w label i positive dimension fits _ _
    (MeasuredSortedBlock.prepare_spec A w label i positive dimension fits)

def runChecked {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) (i : Fin k)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (List (Finset (Edge n))) × Nat :=
  runWith A w label i (fun () => MeasuredSortedBlock.prepareCheckedBalanced A w label i fits)

def budgetChecked (n width : Nat) : Nat :=
  budgetWith n width (MeasuredSortedBlock.budgetCheckedBalanced n width)

theorem run_checked_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (i : Fin k) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runChecked A w label i fits).1 =
      (if accepts A w label i then some (localCuts A w (block A label i)) else none) ∧
    (runChecked A w label i fits).2 ≤ budgetChecked n width :=
  run_spec_with A w label i positive dimension fits _ _
    (MeasuredSortedBlock.prepare_spec_checked_balanced A w label i positive dimension fits)

theorem accepted_short {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (i : Fin k) (positive : 0 < n) (pass : accepts A w label i = true) :
    (localCuts A w (block A label i)).length ≤ 2*n := by
  let S := block A label i
  let B := restrict A S
  change (decide (originalTotal B w < 1 ∨ Accepted B w) ||
    decide (SortedSurplusGuard.admits B w (members label i).card)) = true at pass
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at pass
  by_cases small : originalTotal B w < 1
  · change (localCuts A w S).length ≤ _
    change (if originalTotal B w < 1 then [∅] else NormalizedSurplusQuota.cuts B w).length ≤ _
    rw [ite_eq_left small, List.length_singleton]
    omega
  · change (localCuts A w S).length ≤ _
    change (if originalTotal B w < 1 then [∅] else NormalizedSurplusQuota.cuts B w).length ≤ _
    rw [ite_eq_right small]
    rcases pass with legacy | sorted
    · exact (SurplusExcessWire.family_spec B w (legacy.resolve_left small)).2.1
    · obtain ⟨t, witness⟩ := (SortedSurplusGuard.admits_iff B w _).mp sorted
      exact (LabelledLocalSpan.block_cuts A w label i t witness).2.1

end DirectedFlowCutGap.MeteredSortedLabels
