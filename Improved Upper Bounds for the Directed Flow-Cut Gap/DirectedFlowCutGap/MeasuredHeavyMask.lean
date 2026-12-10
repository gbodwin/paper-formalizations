import DirectedFlowCutGap.HeavyResidualSurplusQuota
import DirectedFlowCutGap.MeasuredCommonArcs

/-! Scan the paid heavy arcs of the original framed graph with binary
comparisons, and build the remaining adjacency by indexed mask reads. -/
namespace DirectedFlowCutGap.MeasuredHeavyMask

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge arcSet_value)
open HeavyResidualSurplusQuota (heavy remove)
open MeasuredCommonArcs (maskSupport mem_maskSupport)

private def eighth : Fraction := ⟨[true], [false, false, false, true], by decide⟩

private theorem eighth_value : (decode eighth).value = (1/8 : ℚ≥0) := by rfl

def atThreshold {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) : Finset (Edge n) :=
  (RationalExactEdgeOracle.arcSet A).filter fun e => (decode cutoff).value ≤ originalWeight A w e

private def inspect {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (e : Edge n) :
    Bool × Nat :=
  if A[e.1.val][e.2.val] then
    let compared := BinaryRational.le cutoff w[e.1.val][e.2.val]
    (compared.1, compared.2 + 5)
  else (false, 4)

private theorem inspect_value {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (e : Edge n) :
    (inspect A w cutoff e).1 = true ↔ e ∈ atThreshold A w cutoff := by
  have actual : e ∈ graphEdges (graph A) ↔ A[e.1.val][e.2.val] = true :=
    mem_graphEdges _ _
  by_cases present : A[e.1.val][e.2.val] = true
  · have compared : (BinaryRational.le cutoff w[e.1.val][e.2.val]).1 = true ↔
        (decode cutoff).value ≤ originalWeight A w e := by
      rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
        ← MeasuredUnitBudgetPreparation.arcFraction_value A w e]
      simp [MeasuredUnitBudgetPreparation.arcFraction, present]
    simpa only [inspect, present, ite_true, atThreshold, Finset.mem_filter, arcSet_value,
      actual, true_and] using compared
  · simp [inspect, present, atThreshold, arcSet_value, actual]

private def inspectBudget (width cutoffWidth : Nat) : Nat := 2048 * (width + cutoffWidth + 1)^2 + 5

private theorem inspect_paid {n width cutoffWidth : Nat} (A : Adjacency n) (w : Weights n)
    (cutoff : Fraction) (e : Edge n)
    (fit : StoredBounded w[e.1.val][e.2.val] width) (within : StoredBounded cutoff cutoffWidth) :
    (inspect A w cutoff e).2 ≤ inspectBudget width cutoffWidth := by
  unfold inspect
  split
  · have left : StoredBounded cutoff (width + cutoffWidth) :=
      BinaryFractionalWalkBounds.stored_mono within (Nat.le_add_left _ _)
    have right : StoredBounded w[e.1.val][e.2.val] (width + cutoffWidth) :=
      BinaryFractionalWalkBounds.stored_mono fit (Nat.le_add_right _ _)
    exact Nat.add_le_add_right (BinaryRational.le_charge left right) 5
  · unfold inspectBudget
    omega

private def layoutWork (n : Nat) : Nat := 28 * n * n + 16 * n + 10

def scanAt {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) : (Adjacency n × Adjacency n) × Nat :=
  let cells : Vector (Vector (Bool × Nat) n) n :=
    Vector.ofFn fun u => Vector.ofFn fun v => inspect A w cutoff (u, v)
  let paid : Adjacency n := Vector.ofFn fun u => Vector.ofFn fun v => cells[u.val][v.val].1
  let residual : Adjacency n :=
    Vector.ofFn fun u => Vector.ofFn fun v => A[u.val][v.val] && !paid[u.val][v.val]
  let fees := (RetainedTapeInput.allPairs n).map fun e => cells[e.1.val][e.2.val].2
  ((paid, residual), fees.sum + layoutWork n)

def budgetAt (n width cutoffWidth : Nat) : Nat := n * n * inspectBudget width cutoffWidth + layoutWork n

theorem budgetAt_mono {n m width limit cutoff wideCutoff : Nat} (vertices : n ≤ m)
    (weightWidth : width ≤ limit) (cutoffWidth : cutoff ≤ wideCutoff) :
    budgetAt n width cutoff ≤ budgetAt m limit wideCutoff := by
  unfold budgetAt inspectBudget layoutWork
  gcongr

private theorem scan_support {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) :
    maskSupport (scanAt A w cutoff).1.1 = atThreshold A w cutoff := by
  apply Finset.ext
  intro e
  rw [mem_maskSupport]
  simpa only [scanAt, Vector.getElem_ofFn, Fin.eta] using inspect_value A w cutoff e

private theorem withoutPaid {n : Nat} (A paid : Adjacency n) :
    (Vector.ofFn fun (u : Fin n) => Vector.ofFn fun (v : Fin n) =>
      A[u.val][v.val] && !paid[u.val][v.val]) = remove A (maskSupport paid) := by
  apply Vector.ext
  intro u hu
  apply Vector.ext
  intro v hv
  let e : Edge n := (⟨u, hu⟩, ⟨v, hv⟩)
  have tested : decide (e ∈ maskSupport paid) = paid[u][v] :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_maskSupport paid e))
  simp only [Vector.getElem_ofFn, remove]
  exact congrArg (fun b => A[u][v] && !b) tested.symm

private theorem scan_residual {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) :
    (scanAt A w cutoff).1.2 = remove A (atThreshold A w cutoff) := by
  rw [← scan_support A w cutoff]
  exact withoutPaid A (scanAt A w cutoff).1.1

private theorem scan_paid {n width cutoffWidth : Nat} (A : Adjacency n) (w : Weights n)
    (cutoff : Fraction) (within : StoredBounded cutoff cutoffWidth)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (scanAt A w cutoff).2 ≤ budgetAt n width cutoffWidth := by
  let fees := (RetainedTapeInput.allPairs n).map fun e => (inspect A w cutoff (e.1, e.2)).2
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ inspectBudget width cutoffWidth := by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
    exact inspect_paid A w cutoff (e.1, e.2) (fit _) within
  have amount : fees.length = n * n := by simp [fees, RetainedTapeInput.allPairs]
  have paid := List.sum_le_length_nsmul fees _ each
  rw [amount, nsmul_eq_mul] at paid
  simp only [scanAt, Vector.getElem_ofFn, Fin.eta]
  change fees.sum + layoutWork n ≤ n * n * inspectBudget width cutoffWidth + layoutWork n
  exact Nat.add_le_add_right paid (layoutWork n)

theorem scan_spec_at {n width cutoffWidth : Nat} (A : Adjacency n) (w : Weights n)
    (cutoff : Fraction) (within : StoredBounded cutoff cutoffWidth)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    maskSupport (scanAt A w cutoff).1.1 = atThreshold A w cutoff ∧
      (scanAt A w cutoff).1.2 = remove A (atThreshold A w cutoff) ∧
      (scanAt A w cutoff).2 ≤ budgetAt n width cutoffWidth :=
  ⟨scan_support A w cutoff, scan_residual A w cutoff, scan_paid A w cutoff within fit⟩

def scan {n : Nat} (A : Adjacency n) (w : Weights n) : (Adjacency n × Adjacency n) × Nat :=
  scanAt A w eighth

def budget (n width : Nat) : Nat := budgetAt n width 4

theorem scan_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    maskSupport (scan A w).1.1 = heavy A w ∧
      (scan A w).1.2 = remove A (heavy A w) ∧
      (scan A w).2 ≤ budget n width := by
  have fits : StoredBounded eighth 4 := ⟨by decide, by decide⟩
  simpa only [scan, budget, atThreshold, heavy, eighth_value] using scan_spec_at A w eighth fits fit

end DirectedFlowCutGap.MeasuredHeavyMask
