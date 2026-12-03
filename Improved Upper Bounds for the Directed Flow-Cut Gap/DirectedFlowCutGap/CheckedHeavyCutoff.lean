import DirectedFlowCutGap.MeasuredHeavyMask
import DirectedFlowCutGap.BinaryVectorAccess

/-! Read the heavy cutoff's reached input cells through checked binary
indices. The two output flags share the same adjacency read. -/
namespace DirectedFlowCutGap.CheckedHeavyCutoff

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (Fraction StoredBounded decode)
open BinaryVectorAccess (readMatrix)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge arcSet_value)
open MeasuredHeavyMask (atThreshold)
open HeavyResidualSurplusQuota (remove)
open MeasuredCommonArcs (maskSupport mem_maskSupport)

private def cell {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (e : Edge n) :
    (Bool × Bool) × Nat :=
  let present := readMatrix A e.1 e.2
  if present.1 then
    let length := readMatrix w e.1 e.2
    let compared := BinaryRational.le cutoff length.1
    ((compared.1, !compared.1), present.2 + length.2 + compared.2 + 8)
  else ((false, false), present.2 + 6)

private theorem cell_value {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (e : Edge n) :
    (cell A w cutoff e).1 =
      (decide (e ∈ atThreshold A w cutoff), A[e.1.val][e.2.val] && !decide (e ∈ atThreshold A w cutoff)) := by
  have actual : e ∈ graphEdges (graph A) ↔ A[e.1.val][e.2.val] = true := mem_graphEdges _ _
  by_cases present : A[e.1.val][e.2.val] = true
  · have comparison : (BinaryRational.le cutoff w[e.1.val][e.2.val]).1 =
        decide ((decode cutoff).value ≤ originalWeight A w e) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
        ← MeasuredUnitBudgetPreparation.arcFraction_value A w e]
      simp [MeasuredUnitBudgetPreparation.arcFraction, present]
    simp only [cell, BinaryVectorAccess.readMatrix_value, present, ite_true, comparison,
      atThreshold, Finset.mem_filter, arcSet_value, actual, true_and, Bool.true_and]
  · simp [cell, present, atThreshold, arcSet_value, actual]

private def cellBudget (width cutoffWidth : Nat) : Nat :=
  2048 * (width + cutoffWidth + 1)^2 + 4 * BinaryVectorAccess.budget width + 8

private theorem cell_paid {n width cutoffWidth : Nat} (A : Adjacency n) (w : Weights n)
    (cutoff : Fraction) (e : Edge n) (dimension : n.size ≤ width)
    (within : StoredBounded cutoff cutoffWidth) (fit : StoredBounded w[e.1.val][e.2.val] width) :
    (cell A w cutoff e).2 ≤ cellBudget width cutoffWidth := by
  have presence := BinaryVectorAccess.readMatrix_paid A e.1 e.2 dimension dimension
  have weight := BinaryVectorAccess.readMatrix_paid w e.1 e.2 dimension dimension
  have first := BinaryFractionalWalkBounds.stored_mono within (Nat.le_add_left cutoffWidth width)
  have second := BinaryFractionalWalkBounds.stored_mono fit (Nat.le_add_right width cutoffWidth)
  have arithmetic := BinaryRational.le_charge first second
  unfold cell
  dsimp only
  split
  · simp only [BinaryVectorAccess.readMatrix_value]
    unfold cellBudget
    omega
  · unfold cellBudget
    omega

private def layout (n : Nat) : Nat := 28*n*n + 16*n + 10

def scan {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) :
    (Adjacency n × Adjacency n) × Nat :=
  let scanned := Vector.ofFn fun (u : Fin n) => Vector.ofFn fun (v : Fin n) => cell A w cutoff (u,v)
  let paid := Vector.ofFn fun (u : Fin n) => Vector.ofFn fun (v : Fin n) => scanned[u.val][v.val].1.1
  let residual := Vector.ofFn fun (u : Fin n) => Vector.ofFn fun (v : Fin n) => scanned[u.val][v.val].1.2
  let fees := (RetainedTapeInput.allPairs n).map fun e => scanned[e.1.val][e.2.val].2
  ((paid, residual), fees.sum + layout n)

def budget (n width cutoffWidth : Nat) : Nat := n*n * cellBudget width cutoffWidth + layout n

theorem scan_spec {n width cutoffWidth : Nat} (A : Adjacency n) (w : Weights n)
    (cutoff : Fraction) (dimension : n.size ≤ width)
    (within : StoredBounded cutoff cutoffWidth)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    maskSupport (scan A w cutoff).1.1 = atThreshold A w cutoff ∧
      (scan A w cutoff).1.2 = remove A (atThreshold A w cutoff) ∧
      (scan A w cutoff).2 ≤ budget n width cutoffWidth := by
  refine ⟨?_, ?_, ?_⟩
  · ext e
    rw [mem_maskSupport]
    simp only [scan, Vector.getElem_ofFn, Fin.eta, cell_value, decide_eq_true_eq]
  · apply Vector.ext
    intro u hu
    apply Vector.ext
    intro v hv
    let e : Edge n := (⟨u, hu⟩, ⟨v, hv⟩)
    simp only [scan, remove, Vector.getElem_ofFn]
    exact congrArg Prod.snd (cell_value A w cutoff e)
  · let fees := (RetainedTapeInput.allPairs n).map fun e => (cell A w cutoff e).2
    have each (fee : Nat) (member : fee ∈ fees) : fee ≤ cellBudget width cutoffWidth := by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
      exact cell_paid A w cutoff e dimension within (fit e)
    have amount : fees.length = n*n := by simp [fees, RetainedTapeInput.allPairs]
    have paid := List.sum_le_length_nsmul fees _ each
    rw [amount, nsmul_eq_mul] at paid
    simp only [scan, Vector.getElem_ofFn, Fin.eta]
    change fees.sum + layout n ≤ n*n * cellBudget width cutoffWidth + layout n
    exact Nat.add_le_add_right paid (layout n)

end DirectedFlowCutGap.CheckedHeavyCutoff
