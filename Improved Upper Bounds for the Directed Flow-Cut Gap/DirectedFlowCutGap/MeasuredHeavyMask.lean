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

private def inspect {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    Bool × Nat :=
  if A[e.1.val][e.2.val] then
    let compared := BinaryRational.le eighth w[e.1.val][e.2.val]
    (compared.1, compared.2 + 5)
  else (false, 4)

private theorem inspect_value {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (inspect A w e).1 = true ↔ e ∈ heavy A w := by
  have actual : e ∈ graphEdges (graph A) ↔ A[e.1.val][e.2.val] = true :=
    mem_graphEdges _ _
  by_cases present : A[e.1.val][e.2.val] = true
  · have compared :
        (BinaryRational.le eighth w[e.1.val][e.2.val]).1 = true ↔
          (1 / 8 : ℚ≥0) ≤ originalWeight A w e := by
      rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, eighth_value,
        ← MeasuredUnitBudgetPreparation.arcFraction_value A w e]
      simp [MeasuredUnitBudgetPreparation.arcFraction, present]
    simpa only [inspect, present, ite_true, heavy, Finset.mem_filter, arcSet_value,
      actual, true_and] using compared
  · simp [inspect, present, heavy, arcSet_value, actual]

private def inspectBudget (width : Nat) : Nat := 2048 * (width + 5)^2 + 5

private theorem inspect_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n)
    (fit : StoredBounded w[e.1.val][e.2.val] width) :
    (inspect A w e).2 ≤ inspectBudget width := by
  unfold inspect
  split
  · have left : StoredBounded eighth (width + 4) := by
      have base : StoredBounded eighth 4 := ⟨by decide, by decide⟩
      exact BinaryFractionalWalkBounds.stored_mono base (by omega)
    have right : StoredBounded w[e.1.val][e.2.val] (width + 4) :=
      BinaryFractionalWalkBounds.stored_mono fit (Nat.le_add_right width 4)
    unfold inspectBudget
    exact Nat.add_le_add_right (BinaryRational.le_charge left right) 5
  · unfold inspectBudget
    omega

private def layoutWork (n : Nat) : Nat := 28 * n * n + 16 * n + 10

def scan {n : Nat} (A : Adjacency n) (w : Weights n) : (Adjacency n × Adjacency n) × Nat :=
  let cells : Vector (Vector (Bool × Nat) n) n :=
    Vector.ofFn fun u => Vector.ofFn fun v => inspect A w (u, v)
  let paid : Adjacency n := Vector.ofFn fun u => Vector.ofFn fun v => cells[u.val][v.val].1
  let residual : Adjacency n :=
    Vector.ofFn fun u => Vector.ofFn fun v => A[u.val][v.val] && !paid[u.val][v.val]
  let fees := (RetainedTapeInput.allPairs n).map fun e => cells[e.1.val][e.2.val].2
  ((paid, residual), fees.sum + layoutWork n)

def budget (n width : Nat) : Nat := n * n * inspectBudget width + layoutWork n

private theorem scan_support {n : Nat} (A : Adjacency n) (w : Weights n) :
    maskSupport (scan A w).1.1 = heavy A w := by
  apply Finset.ext
  intro e
  rw [mem_maskSupport]
  simpa only [scan, Vector.getElem_ofFn, Fin.eta] using inspect_value A w e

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

private theorem scan_residual {n : Nat} (A : Adjacency n) (w : Weights n) :
    (scan A w).1.2 = remove A (heavy A w) := by
  rw [← scan_support A w]
  exact withoutPaid A (scan A w).1.1

private theorem scan_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (scan A w).2 ≤ budget n width := by
  let fees := (RetainedTapeInput.allPairs n).map fun e => (inspect A w (e.1, e.2)).2
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ inspectBudget width := by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
    exact inspect_paid A w (e.1, e.2) (fit _)
  have amount : fees.length = n * n := by simp [fees, RetainedTapeInput.allPairs]
  have paid := List.sum_le_length_nsmul fees _ each
  rw [amount, nsmul_eq_mul] at paid
  simp only [scan, Vector.getElem_ofFn, Fin.eta]
  change fees.sum + layoutWork n ≤ n * n * inspectBudget width + layoutWork n
  exact Nat.add_le_add_right paid (layoutWork n)

theorem scan_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    maskSupport (scan A w).1.1 = heavy A w ∧
      (scan A w).1.2 = remove A (heavy A w) ∧
      (scan A w).2 ≤ budget n width :=
  ⟨scan_support A w, scan_residual A w, scan_paid A w fit⟩

end DirectedFlowCutGap.MeasuredHeavyMask
