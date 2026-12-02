import DirectedFlowCutGap.BinarySurplusExcess
import DirectedFlowCutGap.MeasuredCommonArcs

/-! A scan records the reached binary excess and summation work on the
complement of a supplied mandatory-arc mask. -/
namespace DirectedFlowCutGap.MeasuredExcessSum

open scoped NNRat BigOperators
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open MeasuredCommonArcs (maskSupport mem_maskSupport)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_value arcFraction_stored)
open BinarySurplusExcess (scaledCell scaledCell_spec cellBudget)

private def inspect {n : Nat} (A : Adjacency n) (w : Weights n) (skip : Adjacency n)
    (factor : Bits) (e : Edge n) : Fraction × Nat :=
  if skip[e.1.val][e.2.val] then (BinaryRational.zero, 4) else
    let observed := scaledCell factor (arcFraction A w e)
    (observed.1, observed.2 + 5)

private theorem inspect_spec {n B : Nat} (A : Adjacency n) (w : Weights n) (skip : Adjacency n)
    (factor : Bits) (e : Edge n) (one : 1 ≤ B) (size : factor.length ≤ B)
    (fits : StoredBounded w[e.1.val][e.2.val] B) :
    (decode (inspect A w skip factor e).1).value =
        (if e ∈ maskSupport skip then 0 else (value factor : ℚ≥0) * originalWeight A w e - 1) ∧
      StoredBounded (inspect A w skip factor e).1 (2*B+1) ∧
      (inspect A w skip factor e).2 ≤ cellBudget B + 5 := by
  obtain ⟨val, stored, paid⟩ := scaledCell_spec factor (arcFraction A w e) one size
    (arcFraction_stored A w e one fits)
  by_cases present : skip[e.1.val][e.2.val] = true
  · simp only [inspect, present, ite_true, mem_maskSupport]
    exact ⟨by simp, BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored
      (by omega), by omega⟩
  · simp only [inspect, mem_maskSupport, present, Bool.false_eq_true, ite_false]
    exact ⟨by simpa only [arcFraction_value] using val, stored, Nat.add_le_add_right paid 5⟩

private theorem sum_value (xs : List Fraction) :
    (decode (BinaryFractionalRows.sum xs).1).value =
      (xs.map (fun f => (decode f).value)).sum := by
  induction xs with
  | nil => simp [BinaryFractionalRows.sum]
  | cons a rest ih =>
    simp only [BinaryFractionalRows.sum, List.map_cons, List.sum_cons, BinaryRational.add_decode,
      RawNonnegativeRational.Code.value_add]
    rw [ih]

private def layoutWork (n : Nat) : Nat := 24*n*n + 16*n + 16

def scan {n : Nat} (A : Adjacency n) (w : Weights n) (skip : Adjacency n) (factor : Bits) :
    Fraction × Nat :=
  let cells := (RetainedTapeInput.allPairs n).map (inspect A w skip factor)
  let total := BinaryFractionalRows.sum (cells.map Prod.fst)
  (total.1, total.2 + (cells.map Prod.snd).sum + layoutWork n)

def budget (n B : Nat) : Nat :=
  BinaryFractionalRows.sumBound (n*n) (2*B+1) + n*n*(cellBudget B+5) + layoutWork n

theorem scan_spec {n B : Nat} (A : Adjacency n) (w : Weights n) (skip : Adjacency n)
    (factor : Bits) (one : 1 ≤ B) (size : factor.length ≤ B)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] B) :
    (decode (scan A w skip factor).1).value =
      (∑ e ∈ Finset.univ \ maskSupport skip, ((value factor : ℚ≥0) * originalWeight A w e - 1)) ∧
      StoredBounded (scan A w skip factor).1 (n*n*(2*B+1+1)+1) ∧
      (scan A w skip factor).2 ≤ budget n B := by
  let labels := RetainedTapeInput.allPairs n
  let cells := labels.map (inspect A w skip factor)
  let fields := cells.map Prod.fst
  let fees := cells.map Prod.snd
  have count : labels.length = n*n := by simp [labels, RetainedTapeInput.allPairs]
  have countFields : fields.length = n*n := by simpa only [fields, cells, List.length_map] using count
  have countFees : fees.length = n*n := by simpa only [fees, cells, List.length_map] using count
  have bound (f : Fraction) (member : f ∈ fields) : StoredBounded f (2*B+1) := by
    simp only [fields, cells, List.map_map, Function.comp_def, List.mem_map] at member
    obtain ⟨e, _, rfl⟩ := member
    exact (inspect_spec A w skip factor e one size (fits e)).2.1
  have paid (fee : Nat) (member : fee ∈ fees) : fee ≤ cellBudget B + 5 := by
    simp only [fees, cells, List.map_map, Function.comp_def, List.mem_map] at member
    obtain ⟨e, _, rfl⟩ := member
    exact (inspect_spec A w skip factor e one size (fits e)).2.2
  have storage := BinaryFractionalRows.sum_stored_bound fields (2*B+1)
    (fun f found => BinaryFractionalRows.stored_raw_bound (bound f found))
  have sumPaid := BinaryFractionalRows.sum_charge fields (2*B+1) bound
  have cellPaid := List.sum_le_length_nsmul fees _ paid
  rw [countFields] at storage sumPaid
  rw [countFees, nsmul_eq_mul] at cellPaid
  refine ⟨?_, storage, ?_⟩
  · change (decode (BinaryFractionalRows.sum fields).1).value = _
    rw [sum_value]
    simp only [fields, cells, List.map_map, Function.comp_def]
    have all (e : Edge n) := (inspect_spec A w skip factor e one size (fits e)).1
    simp only [all]
    rw [← List.sum_toFinset _ (RetainedTapeInput.allPairs_nodup n)]
    have labelSet : labels.toFinset = (Finset.univ : Finset (Edge n)) := by
      ext e
      simp [labels]
    have complement : (Finset.univ : Finset (Edge n)).filter (fun e => e ∉ maskSupport skip) =
        Finset.univ \ maskSupport skip := by
      ext e
      simp
    rw [labelSet, ← complement, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases present : e ∈ maskSupport skip <;> simp [present]
  · change (BinaryFractionalRows.sum fields).2 + fees.sum + layoutWork n ≤ budget n B
    exact Nat.add_le_add_right (Nat.add_le_add sumPaid cellPaid) _
end DirectedFlowCutGap.MeasuredExcessSum
