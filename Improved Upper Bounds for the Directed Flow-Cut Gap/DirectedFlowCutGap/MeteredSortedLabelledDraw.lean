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

private def prep {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (List (List (Finset (Edge n)))) × Nat :=
  let consistent := MeteredLabels.run A label
  if consistent.1 then
    let blockList := collect (fun i => MeteredSortedLabels.run A w label i positive fits) (ordered A label)
    (blockList.1, consistent.2+blockList.2+16*(n*n+1)^2+8)
  else (none,consistent.2+6)

def prepBudget (n k width : Nat) : Nat :=
  MeteredLabels.budget n k + k*(MeteredSortedLabels.budget n width+4)+16*(n*n+1)^2+11

private theorem prep_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prep A w label positive fits).1 = (if LocalSpanDraw.checkSorted A w label then
      some (lists A w label) else none) ∧
    (prep A w label positive fits).2 ≤ prepBudget n k width := by
  let consistent := MeteredLabels.run A label
  let step := fun i => MeteredSortedLabels.run A w label i positive fits
  let accepts := MeteredSortedLabels.accepts A w label
  have checked := MeteredLabels.run_spec A label
  have output := collect_spec step (fun i => localCuts A w (block A label i))
    accepts (MeteredSortedLabels.budget n width)
    (fun i => MeteredSortedLabels.run_spec A w label i positive dimension fits) (ordered A label)
  have card : (ordered A label).length ≤ k := ordered_length_labels A label
  have paid := output.2
  have limit := paid.trans (Nat.add_le_add_right (Nat.mul_le_mul_right
    (MeteredSortedLabels.budget n width+4) card) 3)
  have same : LocalSpanDraw.checkSorted A w label = (consistent.1 && (ordered A label).all accepts) := by
    rw [checked.1]
    change (_ && (List.finRange k).all accepts) = _
    rw [active_accepts]
  rw [same]
  unfold prepBudget
  change (if consistent.1 then ((collect step (ordered A label)).1,
    consistent.2+(collect step (ordered A label)).2+16*(n*n+1)^2+8) else (none, consistent.2+6)).1 = _ ∧
    (if consistent.1 then ((collect step (ordered A label)).1,
    consistent.2+(collect step (ordered A label)).2+16*(n*n+1)^2+8) else (none, consistent.2+6)).2 ≤ _
  have consistentPaid : consistent.2 ≤ MeteredLabels.budget n k := checked.2
  cases yes : consistent.1 with
  | false => simp only [Bool.false_eq_true,ite_false,Bool.false_and,true_and]; omega
  | true => simp only [ite_true,Bool.true_and,output.1,lists,eq_self,true_and]; omega

def run {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) (positive : 1 ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Option (Draw n) × Nat :=
  MeteredPreparedDraw.run (prep A w label positive fits) trials tape

def budget (n k width trials : Nat) : Nat :=
  prepBudget n k width+MeteredPreparedDraw.budget n trials

theorem run_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) (limited : k ≤ n) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w label trials tape positive fits).1 = LocalSpanDraw.drawSorted A w label trials tape ∧
      (run A w label trials tape positive fits).2 ≤ budget n k width trials := by
  have initial := prep_spec A w label positive dimension fits
  obtain ⟨drawn, paid⟩ := MeteredPreparedDraw.run_spec (prep A w label positive fits)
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

end DirectedFlowCutGap.MeteredSortedLabelledDraw
