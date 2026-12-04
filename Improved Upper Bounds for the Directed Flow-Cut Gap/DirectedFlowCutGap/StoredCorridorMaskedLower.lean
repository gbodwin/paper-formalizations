import DirectedFlowCutGap.StoredCorridorMaskEvaluation

namespace DirectedFlowCutGap.StoredCorridorMaskedLower

open scoped NNRat BigOperators
open BinaryRational (Fraction StoredBounded decode zero)
open BinaryFractionalRows (Row get)
open BinaryFractionalWalkOracle (Adjacency adjacent)
open RationalExactEdgeOracle (Edge uncoveredTwoHopMiddles)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorScore (price)
open EncodedRoundingInput (tabulate tabulate_bound arrayBound)
open MeasuredDirectDemandMask (labelEq labelEq_value labelEq_paid comparisonCap)

variable {n : ℕ}

private def hopGate (A : Adjacency n) (fixed : Mask n) (s t u : Fin n) : Bool × ℕ :=
  let leftEqual := labelEq s u
  let rightEqual := labelEq u t
  let leftArc := adjacent A s u
  let rightArc := adjacent A u t
  let leftCut := StoredCorridorCutMask.read fixed (s,u)
  let rightCut := StoredCorridorCutMask.read fixed (u,t)
  (!leftEqual.1 && !rightEqual.1 && leftArc.1 && rightArc.1 && !leftCut.1 && !rightCut.1,
    leftEqual.2 + rightEqual.2 + leftArc.2 + rightArc.2 + leftCut.2 + rightCut.2 + 5)

private theorem hopGate_value (A : Adjacency n) (fixed : Mask n) (s t u : Fin n) :
    (hopGate A fixed s t u).1 = true ↔ u ∈ uncoveredTwoHopMiddles A (toCut fixed) s t := by
  simp only [hopGate, uncoveredTwoHopMiddles, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, labelEq_value,
    decide_eq_true_eq, BinaryFractionalWalkOracle.adjacent_value, StoredCorridorCutMask.mem_toCut]
  tauto

private def hopGateBudget (n : ℕ) : ℕ := 2*comparisonCap n+55

private theorem hopGate_paid (A : Adjacency n) (fixed : Mask n) (s t u : Fin n) :
    (hopGate A fixed s t u).2 ≤ hopGateBudget n := by
  have left := labelEq_paid s u
  have right := labelEq_paid u t
  simp only [hopGate, hopGateBudget, adjacent, StoredCorridorCutMask.read,
    EncodedArrayStorage.readCallback]
  omega

private def cell (costs : Row (n*n)) (A : Adjacency n) (fixed : Mask n)
    (s t u : Fin n) : Fraction × ℕ :=
  let gate := hopGate A fixed s t u
  if gate.1 then
    let left := price costs (s,u)
    let right := price costs (u,t)
    let cmp := BinaryRational.le left right
    (if cmp.1 then left else right, gate.2 + cmp.2 + 3)
  else (zero, gate.2 + 1)

private theorem cell_value (costs : Row (n*n)) (A : Adjacency n) (fixed : Mask n)
    (s t u : Fin n) :
    (decode (cell costs A fixed s t u).1).value =
      if u ∈ uncoveredTwoHopMiddles A (toCut fixed) s t then
        min (decode (price costs (s,u))).value (decode (price costs (u,t))).value else 0 := by
  simp only [cell, hopGate_value]
  split
  · let l := price costs (s,u)
    let r := price costs (u,t)
    change (decode (if (BinaryRational.le l r).1 then l else r)).value =
      min (decode l).value (decode r).value
    have comparison : (BinaryRational.le l r).1 = true ↔ (decode l).value ≤ (decode r).value := by
      rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true]
    by_cases yes : (BinaryRational.le l r).1 = true
    · simp only [ite_eq_left yes, min_eq_left (comparison.mp yes)]
    · simp only [ite_eq_right yes, min_eq_right (le_of_not_ge (fun h => yes (comparison.mpr h)))]
  · exact RawNonnegativeRational.Code.value_zero

private def cellBudget (n width : ℕ) : ℕ := hopGateBudget n + 2048*(width+1)^2+3

private theorem cell_bounds (costs : Row (n*n)) (A : Adjacency n) (fixed : Mask n)
    (s t u : Fin n) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (cell costs A fixed s t u).1 width ∧ (cell costs A fixed s t u).2 ≤ cellBudget n width := by
  have gateFit := hopGate_paid A fixed s t u
  unfold cell
  dsimp only
  split
  · let l := price costs (s,u)
    let r := price costs (u,t)
    have leftFit : StoredBounded l width := fit _
    have rightFit : StoredBounded r width := fit _
    have operation := BinaryRational.le_charge leftFit rightFit
    exact ⟨by split <;> assumption,
      Nat.add_le_add_right (Nat.add_le_add gateFit operation) 3⟩
  · exact ⟨⟨by simp [zero], positive⟩, by unfold cellBudget; omega⟩

private theorem sum_values (xs : List Fraction) :
    (decode (BinaryFractionalRows.sum xs).1).value = (xs.map fun f => (decode f).value).sum := by
  induction xs with
  | nil => simp [BinaryFractionalRows.sum]
  | cons a xs ih =>
    simp only [BinaryFractionalRows.sum, BinaryRational.add_decode,
      RawNonnegativeRational.Code.value_add, List.map_cons, List.sum_cons, ih]

private def twoHop (costs : Row (n*n)) (A : Adjacency n) (fixed : Mask n)
    (s t : Fin n) : Fraction × ℕ :=
  let cells := tabulate (cell costs A fixed s t)
  let total := BinaryFractionalRows.sum cells.1.toList
  (total.1, cells.2 + total.2)

private theorem twoHop_value (costs : Row (n*n)) (A : Adjacency n) (fixed : Mask n) (s t : Fin n) :
    (decode (twoHop costs A fixed s t).1).value =
      ∑ u ∈ uncoveredTwoHopMiddles A (toCut fixed) s t,
        min (decode (price costs (s,u))).value (decode (price costs (u,t))).value := by
  unfold twoHop
  dsimp only
  rw [sum_values, EncodedRoundingInput.tabulate_value, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, cell_value]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private def twoHopBudget (n width : ℕ) : ℕ :=
  n * cellBudget n width + arrayBound n + BinaryFractionalRows.sumBound n width

private theorem twoHop_bounds (costs : Row (n*n)) (A : Adjacency n) (fixed : Mask n)
    (s t : Fin n) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (twoHop costs A fixed s t).1 (n*(width+1)+1) ∧
      (twoHop costs A fixed s t).2 ≤ twoHopBudget n width := by
  let f := cell costs A fixed s t
  let cells := tabulate f
  have inList (word : Fraction) (found : word ∈ cells.1.toList) : StoredBounded word width := by
    rw [show cells.1 = Vector.ofFn (fun i => (f i).1) from EncodedRoundingInput.tabulate_value f,
      Vector.toList_ofFn, List.mem_ofFn] at found
    obtain ⟨i, rfl⟩ := found
    exact (cell_bounds costs A fixed s t i positive fit).1
  have tableFee := tabulate_bound f (cellBudget n width) (fun i =>
    (cell_bounds costs A fixed s t i positive fit).2)
  have sumFit := BinaryFractionalRows.sum_stored_bound cells.1.toList width
    (fun a h => BinaryFractionalRows.stored_raw_bound (inList a h))
  have sumFee := BinaryFractionalRows.sum_charge cells.1.toList width inList
  simp only [Vector.length_toList] at sumFit sumFee
  exact ⟨sumFit, Nat.add_le_add tableFee sumFee⟩

def lower (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n)) (required chosen : Mask n) :
    Fraction × ℕ :=
  let fixed := StoredCorridorCutMask.union chosen required
  let base := StoredCorridorMaskEvaluation.score costs fixed.1
  match D with
  | [] => (base.1, fixed.2 + base.2)
  | (s,t)::_ =>
    let residual := twoHop costs A fixed.1 s t
    let result := BinaryRational.add base.1 residual.1
    (result.1, fixed.2 + base.2 + residual.2 + result.2 + 3)

theorem lower_value (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) :
    (decode (lower costs A D required chosen).1).value =
      RationalExactEdgeOracle.firstDemandPriceBound A D (toCut required)
        (fun e => (decode (price costs e)).value) (toCut chosen) := by
  cases D with
  | nil =>
    simp only [lower, RationalExactEdgeOracle.firstDemandPriceBound,
      StoredCorridorMaskEvaluation.score_value, StoredCorridorCutMask.union_cut, add_zero]
  | cons demand demands =>
    rcases demand with ⟨s,t⟩
    simp only [lower, RationalExactEdgeOracle.firstDemandPriceBound, BinaryRational.add_decode,
      RawNonnegativeRational.Code.value_add, StoredCorridorMaskEvaluation.score_value,
      twoHop_value, StoredCorridorCutMask.union_cut]

def lowerBudget (n width : ℕ) : ℕ :=
  (n*n*15 + arrayBound (n*n)) + BinaryFractionalRows.sumBound (n*n) width + twoHopBudget n width +
    2048*(max (n*n*(width+1)+1) (n*(width+1)+1)+1)^2+3

theorem lower_bounds (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (lower costs A D required chosen).1 (StoredCorridorScore.lowerWidth n width) ∧
      (lower costs A D required chosen).2 ≤ lowerBudget n width := by
  let fixed := StoredCorridorCutMask.union chosen required
  let sWidth := n*n*(width+1)+1
  let rWidth := n*(width+1)+1
  let cWidth := max sWidth rWidth
  have unionFee := StoredCorridorCutMask.union_paid chosen required
  obtain ⟨baseFit, baseFee⟩ := StoredCorridorMaskEvaluation.score_bounds costs fixed.1 positive fit
  cases D with
  | nil =>
    exact ⟨BinaryFractionalWalkBounds.stored_mono baseFit (by unfold StoredCorridorScore.lowerWidth; omega),
      (Nat.add_le_add unionFee baseFee).trans (by unfold lowerBudget; omega)⟩
  | cons d ds =>
    rcases d with ⟨u,v⟩
    let residue := twoHop costs A fixed.1 u v
    obtain ⟨restFit, restFee⟩ := twoHop_bounds costs A fixed.1 u v positive fit
    have sumFit := BinaryRational.add_stored_bounded
      (BinaryFractionalRows.stored_raw_bound baseFit) (BinaryFractionalRows.stored_raw_bound restFit)
    have sumFee : (BinaryRational.add (StoredCorridorMaskEvaluation.score costs fixed.1).1 residue.1).2 ≤
        2048*(cWidth+1)^2 :=
      BinaryRational.add_charge (BinaryFractionalWalkBounds.stored_mono baseFit (le_max_left _ _))
        (BinaryFractionalWalkBounds.stored_mono restFit (le_max_right _ _))
    exact ⟨sumFit, Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add unionFee baseFee)
      restFee) sumFee) 3⟩

end DirectedFlowCutGap.StoredCorridorMaskedLower
