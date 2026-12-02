import DirectedFlowCutGap.MeteredLabels
import DirectedFlowCutGap.MeteredLabelledBlocks
import DirectedFlowCutGap.UsedSurplusLabels

/-! Prepare and retain one local list per label actually used by a vertex. -/
namespace DirectedFlowCutGap.MeteredLabelledPreparation

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open BinaryRational (StoredBounded)
open UsedSurplusLabels (accepted ordered ordered_length)

private def collect {ι A : Type} (step : ι → Option A × Nat) : List ι → Option (List A) × Nat
  | [] => (some [],3)
  | i :: rest =>
    let reached := step i
    match reached.1 with
    | none => (none,reached.2+4)
    | some row =>
      let remaining := collect step rest
      (remaining.1.map (row :: ·),reached.2+remaining.2+4)

private theorem collect_spec {ι A : Type} (step : ι → Option A × Nat)
    (item : ι → A) (passes : ι → Bool) (cap : Nat)
    (wellFormed : ∀ i, (step i).1 = (if passes i then some (item i) else none) ∧ (step i).2 ≤ cap)
    (rows : List ι) :
    (collect step rows).1 = (if rows.all passes then some (rows.map item) else none) ∧
      (collect step rows).2 ≤ rows.length*(cap+4)+3 := by
  induction rows with
  | nil => simp [collect]
  | cons i rest ih =>
    have reached := wellFormed i
    unfold collect
    dsimp only
    rw [reached.1]
    cases fits : passes i with
    | false =>
      simp only [fits, Bool.false_eq_true, ite_false, List.all_cons, Bool.false_and, true_and]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    | true =>
      simp only [fits, ite_true, List.all_cons, Bool.true_and, List.map_cons, ih.1]
      constructor
      · cases rest.all passes <;> simp
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

def lists {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) :
    List (List (Finset (Edge n))) :=
  (ordered label).map fun i => RefinedSurplusBlocks.localCuts A w (LabelledSurplusDraw.block A label i)

def run {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) :
    Option (List (List (Finset (Edge n)))) × Nat :=
  let consistency := MeteredLabels.run A label
  if consistency.1 then
    let prepared := collect (MeteredLabelledBlocks.run A w label) (ordered label)
    (prepared.1,consistency.2+prepared.2+8*n*(n+1)+10)
  else (none,consistency.2+6)

def budget (n k width : Nat) : Nat :=
  MeteredLabels.budget n k + n*(MeteredLabelledBlocks.budget n width+4) + 8*n*(n+1)+13

theorem run_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w label).1 = (if LabelledSurplusDraw.check A w label then some (lists A w label) else none) ∧
      (run A w label).2 ≤ budget n k width := by
  let rows := ordered label
  let step := MeteredLabelledBlocks.run A w label
  let consistency := MeteredLabels.run A label
  let passes (i : Fin k) := decide (accepted A w label i)
  have tested : consistency.1 = ((RetainedTapeInput.allPairs n).all fun e =>
      !A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) := (MeteredLabels.run_spec A label).1
  have initialPaid : consistency.2 ≤ MeteredLabels.budget n k := (MeteredLabels.run_spec A label).2
  have specs := collect_spec step (fun i =>
    RefinedSurplusBlocks.localCuts A w (LabelledSurplusDraw.block A label i)) passes
    (MeteredLabelledBlocks.budget n width) (fun i => by
      change ((step i).1 = (if decide (accepted A w label i) = true then
        some (RefinedSurplusBlocks.localCuts A w (LabelledSurplusDraw.block A label i)) else none)) ∧ _
      simp only [decide_eq_true_eq]
      exact MeteredLabelledBlocks.run_spec A w label i positive size fits) rows
  have output : (collect step rows).1 = (if rows.all passes then some (lists A w label) else none) := specs.1
  have count : rows.length ≤ n := ordered_length label
  have paid : (collect step rows).2 ≤ n*(MeteredLabelledBlocks.budget n width+4)+3 :=
    specs.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 3)
  rw [UsedSurplusLabels.check_eq, ← tested]
  change (if consistency.1 then ((collect step rows).1,consistency.2+(collect step rows).2+8*n*(n+1)+10)
    else (none,consistency.2+6)).1 = (if consistency.1 && rows.all passes then some (lists A w label) else none) ∧
    (if consistency.1 then ((collect step rows).1,consistency.2+(collect step rows).2+8*n*(n+1)+10)
    else (none,consistency.2+6)).2 ≤ budget n k width
  unfold budget
  cases h : consistency.1 with
  | false => simp only [Bool.false_eq_true,ite_false,Bool.false_and,true_and]; omega
  | true => simp only [ite_true,Bool.true_and,output,true_and]; omega

end DirectedFlowCutGap.MeteredLabelledPreparation
