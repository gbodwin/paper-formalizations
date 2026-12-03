import DirectedFlowCutGap.BalancedQuotaSum
import DirectedFlowCutGap.BinaryFractionalRows
import DirectedFlowCutGap.OptimalQuotaCeiling
import DirectedFlowCutGap.RecordedSortLogBudget

/-! Measure stable descending sort and top-quota summation on encoded fractions.
Canonicalizing or replacing the caller's stored numerator and denominator is unnecessary. -/
namespace DirectedFlowCutGap.BinaryLargestQuota

open scoped NNRat
open BinaryRational (Fraction StoredBounded decode)

abbrev Entry (width : Nat) := {x : Fraction // StoredBounded x width}

def value {width : Nat} (x : Entry width) : ℚ≥0 := (decode x.val).value

private def compare {width : Nat} (a b : Entry width) : Bool × Nat :=
  BinaryRational.le b.val a.val

private theorem compare_value {width : Nat} (a b : Entry width) :
    (compare a b).1 = decide (value b ≤ value a) := by
  apply Bool.eq_iff_iff.mpr
  change (BinaryRational.le b.val a.val).1 = true ↔ decide (value b ≤ value a) = true
  rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true]
  exact ⟨fun good => decide_eq_true good, fun checked => of_decide_eq_true checked⟩

private def ordered {width : Nat} (entries : List (Entry width)) : List (Entry width) × Nat :=
  RecordedSort.sort compare entries

private theorem ordered_spec {width : Nat} (entries : List (Entry width)) :
    (ordered entries).1.map value = OptimalQuotaCeiling.ordered (entries.map value) ∧
    (ordered entries).2 ≤ RecordedSort.budget entries.length (2048*(width+1)^2) := by
  have recorded := RecordedSort.sort_spec compare _ (fun a b => BinaryRational.le_charge b.prop a.prop) entries
  refine ⟨?_, recorded.2⟩
  change (RecordedSort.sort compare entries).1.map value = _
  rw [recorded.1]
  exact List.map_mergeSort (fun a _ b _ => compare_value a b)

private theorem sum_value (items : List Fraction) :
    (decode (BinaryFractionalRows.sum items).1).value = (items.map fun x => (decode x).value).sum := by
  induction items with
  | nil => simp [BinaryFractionalRows.sum, BinaryRational.zero, decode, RawNonnegativeRational.Code.value, BinaryArithmetic.value]
  | cons x xs ih => simp [BinaryFractionalRows.sum, ih]

def run {width : Nat} (count : Nat) (entries : List (Entry width)) : Fraction × Nat :=
  let ranked := ordered entries
  let top := ranked.1.take count
  let total := BinaryFractionalRows.sum (top.map Subtype.val)
  (total.1, ranked.2 + total.2 + 8*top.length+8)

theorem spec {width : Nat} (count : Nat) (entries : List (Entry width)) :
    (decode (run count entries).1).value = OptimalQuotaCeiling.largest count (entries.map value) ∧
      (run count entries).2 ≤ RecordedSort.budget entries.length (2048*(width+1)^2) +
        BinaryFractionalRows.sumBound (min count entries.length) width +
        8*min count entries.length+8 := by
  let top := (ordered entries).1.take count
  have exactOrder := ordered_spec entries
  have topMap : top.map value = (OptimalQuotaCeiling.ordered (entries.map value)).take count := by
    change ((ordered entries).1.take count).map value = _
    rw [List.map_take, exactOrder.1]
  have topLen : top.length = min count entries.length := by
    rw [← List.length_map (f := value), topMap]
    simp [OptimalQuotaCeiling.ordered]
  have sumCost := BinaryFractionalRows.sum_charge (top.map Subtype.val) width (by
    intro x mem
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem
    exact y.prop)
  rw [List.length_map, topLen] at sumCost
  constructor
  · change (decode (BinaryFractionalRows.sum (top.map Subtype.val)).1).value = _
    rw [sum_value, List.map_map]
    change (top.map value).sum = _
    rw [topMap]
    rfl
  · change (ordered entries).2 + (BinaryFractionalRows.sum (top.map Subtype.val)).2 +
      8*top.length+8 ≤ _
    rw [topLen]
    omega

theorem stored {width : Nat} (count : Nat) (entries : List (Entry width)) :
    StoredBounded (run count entries).1 (min count entries.length*(width+1)+1) := by
  let selected := (ordered entries).1.take count
  have length : selected.length = min count entries.length := by
    have sorted := (ordered_spec entries).1
    have lengths := congrArg List.length sorted
    simp only [List.length_map, OptimalQuotaCeiling.ordered, List.length_mergeSort] at lengths
    simp only [selected, List.length_take, lengths]
  have fit (x : Fraction) (hx : x ∈ selected.map Subtype.val) : (decode x).Bounded width := by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact BinaryFractionalRows.stored_raw_bound y.prop
  have result := BinaryFractionalRows.sum_stored_bound (selected.map Subtype.val) width fit
  simpa only [run, selected, List.length_map, length] using result

theorem paid_log {width : Nat} (count : Nat) (entries : List (Entry width)) :
    (run count entries).2 ≤ RecordedSortLogBudget.budget entries.length (2048*(width+1)^2) +
      BinaryFractionalRows.sumBound (min count entries.length) width + 8*min count entries.length+8 := by
  let top := (ordered entries).1.take count
  have exactOrder := (ordered_spec entries).1
  have rankedLength := congrArg List.length exactOrder
  simp only [List.length_map, OptimalQuotaCeiling.ordered, List.length_mergeSort] at rankedLength
  have topLength : top.length = min count entries.length := by
    simp only [top, List.length_take, rankedLength]
  have sortCost : (ordered entries).2 ≤ RecordedSortLogBudget.budget entries.length (2048*(width+1)^2) :=
    RecordedSortLogBudget.sort_paid compare _ (fun a b => BinaryRational.le_charge b.prop a.prop) entries
  have sumCost := BinaryFractionalRows.sum_charge (top.map Subtype.val) width (by
    intro x member
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp member
    exact y.prop)
  rw [List.length_map, topLength] at sumCost
  change (ordered entries).2 + (BinaryFractionalRows.sum (top.map Subtype.val)).2 + 8*top.length+8 ≤ _
  rw [topLength]
  omega

def runBalanced {width : Nat} (count : Nat) (entries : List (Entry width)) : Fraction × Nat :=
  let ranked := ordered entries
  let top := ranked.1.take count
  let total := BalancedQuotaSum.run (top.map Subtype.val)
  (total.1, ranked.2 + total.2 + 8*top.length+8)

theorem balanced_spec {width : Nat} (count : Nat) (entries : List (Entry width)) :
    (decode (runBalanced count entries).1).value = OptimalQuotaCeiling.largest count (entries.map value) ∧
      StoredBounded (runBalanced count entries).1 (min count entries.length*(width+1)+1) ∧
      (runBalanced count entries).2 ≤ RecordedSortLogBudget.budget entries.length (2048*(width+1)^2) +
        BalancedQuotaSum.budget (min count entries.length) width +
        8*min count entries.length+8 := by
  let top := (ordered entries).1.take count
  let chosen := top.map Subtype.val
  have exactOrder := (ordered_spec entries).1
  have topMap : top.map value = (OptimalQuotaCeiling.ordered (entries.map value)).take count := by
    change ((ordered entries).1.take count).map value = _
    rw [List.map_take, exactOrder]
  have topLen : top.length = min count entries.length := by
    rw [← List.length_map (f := value), topMap]
    simp [OptimalQuotaCeiling.ordered]
  have chosenLen : chosen.length = min count entries.length := by
    change (top.map Subtype.val).length = _
    rw [List.length_map,topLen]
  have fits (a : Fraction) (seen : a ∈ chosen) : StoredBounded a width := by
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp seen
    exact entry.prop
  have sums := BalancedQuotaSum.value_width width chosen fits
  have paidSum := BalancedQuotaSum.paid width chosen fits
  have paidSort : (ordered entries).2 ≤ RecordedSortLogBudget.budget entries.length (2048*(width+1)^2) :=
    RecordedSortLogBudget.sort_paid compare _ (fun a b => BinaryRational.le_charge b.prop a.prop) entries
  refine ⟨?_, ?_, ?_⟩
  · change (decode (BalancedQuotaSum.run chosen).1).value = _
    rw [sums.1]
    change ((top.map Subtype.val).map fun x => (decode x).value).sum = _
    rw [List.map_map]
    change (top.map value).sum = _
    rw [topMap]
    rfl
  · change StoredBounded (BalancedQuotaSum.run chosen).1 _
    rw [← chosenLen]
    exact sums.2.2
  · change (ordered entries).2+(BalancedQuotaSum.run chosen).2+8*top.length+8 ≤ _
    rw [chosenLen] at paidSum
    rw [topLen]
    omega

end DirectedFlowCutGap.BinaryLargestQuota
