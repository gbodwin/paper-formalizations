import DirectedFlowCutGap.BinaryCutPriceSelection
import DirectedFlowCutGap.RationalExactEdgeOracle

namespace DirectedFlowCutGap.StoredCorridorScore

open scoped NNRat BigOperators
open BinaryRational (Fraction StoredBounded decode zero)
open BinaryFractionalRows (Row get decodeRow)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge uncoveredTwoHopMiddles)
open EncodedRoundingInput (tabulate tabulate_bound tabulate_get arrayBound)

variable {n : ℕ}

def price (costs : Row (n*n)) (e : Edge n) : Fraction :=
  get costs (finProdFinEquiv e)

private theorem sum_values (xs : List Fraction) :
    (decode (BinaryFractionalRows.sum xs).1).value = (xs.map fun f => (decode f).value).sum := by
  induction xs with
  | nil => simp [BinaryFractionalRows.sum]
  | cons a xs ih =>
    simp only [BinaryFractionalRows.sum, BinaryRational.add_decode,
      RawNonnegativeRational.Code.value_add, List.map_cons, List.sum_cons, ih]

private theorem maskScore_value {m : ℕ} (costs : Row m) (mask : Vector Bool m) :
    (decode (BinaryCutPriceSelection.maskScore costs mask).1).value =
      ∑ i : Fin m, if mask[i.val] then (decode (get costs i)).value else 0 := by
  rw [BinaryCutPriceSelection.maskScore, sum_values, BinaryCutPriceSelection.fields,
    List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  cases b : mask[i.val] <;> simp [Function.comp_apply, b]

def score (costs : Row (n*n)) (cut : Finset (Edge n)) : Fraction × ℕ :=
  let flags := tabulate fun i : Fin (n*n) => (decide (finProdFinEquiv.symm i ∈ cut), 2)
  let value := BinaryCutPriceSelection.maskScore costs flags.1
  (value.1, flags.2 + value.2)

theorem score_value (costs : Row (n*n)) (cut : Finset (Edge n)) :
    (decode (score costs cut).1).value = ∑ e ∈ cut, (decode (price costs e)).value := by
  let index : Edge n ≃ Fin (n*n) := finProdFinEquiv
  have reindex := index.sum_comp
    (fun i => if index.symm i ∈ cut then (decode (get costs i)).value else 0)
  unfold score
  dsimp only
  rw [maskScore_value]
  simp only [tabulate_get, decide_eq_true_eq]
  rw [← reindex]
  simp only [Equiv.symm_apply_apply, price]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

def scoreBound (n width : ℕ) : ℕ :=
  n*n*2 + arrayBound (n*n) + BinaryFractionalRows.sumBound (n*n) width

theorem score_bounds (costs : Row (n*n)) (cut : Finset (Edge n)) {width : ℕ}
    (pos : 1 ≤ width) (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (score costs cut).1 (n*n*(width+1)+1) ∧ (score costs cut).2 ≤ scoreBound n width := by
  let flags := tabulate fun i : Fin (n*n) => (decide (finProdFinEquiv.symm i ∈ cut), 2)
  have maskPaid : flags.2 ≤ n*n*2 + arrayBound (n*n) :=
    tabulate_bound _ _ (fun _ => le_rfl)
  obtain ⟨scoreFit, scorePaid⟩ := BinaryCutPriceSelection.maskScore_charge costs flags.1 pos fit
  exact ⟨scoreFit, Nat.add_le_add maskPaid scorePaid⟩

private def twoHopCell (costs : Row (n*n)) (A : Adjacency n) (fixed : Finset (Edge n))
    (s t u : Fin n) : Fraction × ℕ :=
  if s ≠ u ∧ u ≠ t ∧ A[s.val][u.val] = true ∧ A[u.val][t.val] = true ∧
      (s,u) ∉ fixed ∧ (u,t) ∉ fixed then
    let left := price costs (s,u)
    let right := price costs (u,t)
    let cmp := BinaryRational.le left right
    (if cmp.1 then left else right, cmp.2 + 8)
  else (zero, 8)

private theorem twoHopCell_value (costs : Row (n*n)) (A : Adjacency n)
    (fixed : Finset (Edge n)) (s t u : Fin n) :
    (decode (twoHopCell costs A fixed s t u).1).value =
      if u ∈ uncoveredTwoHopMiddles A fixed s t then
        min (decode (price costs (s,u))).value (decode (price costs (u,t))).value else 0 := by
  unfold twoHopCell uncoveredTwoHopMiddles
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split
  · let l := price costs (s,u)
    let r := price costs (u,t)
    change (decode (if (BinaryRational.le l r).1 then l else r)).value = _
    have leBits : (BinaryRational.le l r).1 = true ↔ (decode l).value ≤ (decode r).value := by
      rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true]
    by_cases cmp : (BinaryRational.le l r).1 = true
    · rw [ite_eq_left cmp, min_eq_left (leBits.mp cmp)]
    · rw [ite_eq_right cmp, min_eq_right (le_of_not_ge (fun le => cmp (leBits.mpr le)))]
  · exact RawNonnegativeRational.Code.value_zero

private def twoHopScore (costs : Row (n*n)) (A : Adjacency n) (fixed : Finset (Edge n))
    (s t : Fin n) : Fraction × ℕ :=
  let cells := tabulate (twoHopCell costs A fixed s t)
  let total := BinaryFractionalRows.sum cells.1.toList
  (total.1, cells.2 + total.2)

private theorem twoHopScore_value (costs : Row (n*n)) (A : Adjacency n)
    (fixed : Finset (Edge n)) (s t : Fin n) :
    (decode (twoHopScore costs A fixed s t).1).value =
      ∑ u ∈ uncoveredTwoHopMiddles A fixed s t,
        min (decode (price costs (s,u))).value (decode (price costs (u,t))).value := by
  unfold twoHopScore
  dsimp only
  rw [sum_values, EncodedRoundingInput.tabulate_value, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, twoHopCell_value]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

def lower (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Finset (Edge n)) : Fraction × ℕ :=
  let fixed := chosen ∪ required
  let base := score costs fixed
  match D with
  | [] => base
  | (s,t)::_ =>
    let residual := twoHopScore costs A fixed s t
    let result := BinaryRational.add base.1 residual.1
    (result.1, base.2 + residual.2 + result.2 + 3)

theorem lower_value (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Finset (Edge n)) :
    (decode (lower costs A D required chosen).1).value =
      RationalExactEdgeOracle.firstDemandPriceBound A D required (fun e => (decode (price costs e)).value) chosen := by
  cases D with
  | nil => simp [lower, RationalExactEdgeOracle.firstDemandPriceBound, score_value]
  | cons demand demands =>
    rcases demand with ⟨s,t⟩
    simp only [lower, RationalExactEdgeOracle.firstDemandPriceBound, BinaryRational.add_decode,
      RawNonnegativeRational.Code.value_add, score_value, twoHopScore_value]

private theorem twoHopCell_bounds (costs : Row (n*n)) (A : Adjacency n) (fixed : Finset (Edge n))
    (s t u : Fin n) {width : ℕ} (pos : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (twoHopCell costs A fixed s t u).1 width ∧
      (twoHopCell costs A fixed s t u).2 ≤ 2048*(width+1)^2+8 := by
  unfold twoHopCell
  split
  · let l := price costs (s,u)
    let r := price costs (u,t)
    have leftFit : StoredBounded l width := fit _
    have rightFit : StoredBounded r width := fit _
    change StoredBounded (if (BinaryRational.le l r).1 then l else r) width ∧
      (BinaryRational.le l r).2+8 ≤ _
    exact ⟨by split <;> assumption, Nat.add_le_add_right (BinaryRational.le_charge leftFit rightFit) 8⟩
  · exact ⟨⟨by simp [zero], pos⟩, by simp⟩

def twoHopBound (n width : ℕ) : ℕ :=
  n*(2048*(width+1)^2+8) + arrayBound n + BinaryFractionalRows.sumBound n width

private theorem twoHopScore_bounds (costs : Row (n*n)) (A : Adjacency n) (fixed : Finset (Edge n))
    (s t : Fin n) {width : ℕ} (pos : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (twoHopScore costs A fixed s t).1 (n*(width+1)+1) ∧
      (twoHopScore costs A fixed s t).2 ≤ twoHopBound n width := by
  let f := twoHopCell costs A fixed s t
  let cells := tabulate f
  have inList (word : Fraction) (h : word ∈ cells.1.toList) : StoredBounded word width := by
    rw [show cells.1 = Vector.ofFn (fun i => (f i).1) from EncodedRoundingInput.tabulate_value f,
      Vector.toList_ofFn, List.mem_ofFn] at h
    obtain ⟨i, rfl⟩ := h
    exact (twoHopCell_bounds costs A fixed s t i pos fit).1
  have tableFee := tabulate_bound f (2048*(width+1)^2+8)
    (fun i => (twoHopCell_bounds costs A fixed s t i pos fit).2)
  have sumFit := BinaryFractionalRows.sum_stored_bound cells.1.toList width
    (fun a h => BinaryFractionalRows.stored_raw_bound (inList a h))
  have sumFee := BinaryFractionalRows.sum_charge cells.1.toList width inList
  simp only [Vector.length_toList] at sumFit sumFee
  exact ⟨sumFit, Nat.add_le_add tableFee sumFee⟩

def lowerWidth (n width : ℕ) : ℕ :=
  (n*n*(width+1)+1) + (n*(width+1)+1) + 2

def lowerBound (n width : ℕ) : ℕ :=
  scoreBound n width + twoHopBound n width +
    2048*(max (n*n*(width+1)+1) (n*(width+1)+1)+1)^2 + 3

theorem lower_bounds (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Finset (Edge n)) {width : ℕ} (pos : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (lower costs A D required chosen).1 (lowerWidth n width) ∧
      (lower costs A D required chosen).2 ≤ lowerBound n width := by
  let fixed := chosen ∪ required
  let sWidth := n*n*(width+1)+1
  let rWidth := n*(width+1)+1
  let cWidth := max sWidth rWidth
  obtain ⟨baseFit, baseFee⟩ := score_bounds costs fixed pos fit
  cases D with
  | nil =>
    change StoredBounded (score costs fixed).1 (lowerWidth n width) ∧
      (score costs fixed).2 ≤ lowerBound n width
    exact ⟨BinaryFractionalWalkBounds.stored_mono baseFit (by unfold lowerWidth; omega),
      baseFee.trans (by unfold lowerBound; omega)⟩
  | cons d ds =>
    rcases d with ⟨u,v⟩
    let residue := twoHopScore costs A fixed u v
    obtain ⟨restFit, restFee⟩ := twoHopScore_bounds costs A fixed u v pos fit
    have sumFit := BinaryRational.add_stored_bounded
      (BinaryFractionalRows.stored_raw_bound baseFit) (BinaryFractionalRows.stored_raw_bound restFit)
    have sumFee : (BinaryRational.add (score costs fixed).1 residue.1).2 ≤ 2048*(cWidth+1)^2 :=
      BinaryRational.add_charge (BinaryFractionalWalkBounds.stored_mono baseFit (le_max_left _ _))
        (BinaryFractionalWalkBounds.stored_mono restFit (le_max_right _ _))
    exact ⟨sumFit, Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add baseFee restFee) sumFee) 3⟩

end DirectedFlowCutGap.StoredCorridorScore
