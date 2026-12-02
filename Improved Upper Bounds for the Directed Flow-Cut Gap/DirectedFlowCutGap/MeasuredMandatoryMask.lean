import DirectedFlowCutGap.MeasuredCommonQuotaPreparation
import DirectedFlowCutGap.MeasuredNearUnitEdgePreparation

/-! Check membership in the mandatory surplus set with raw binary
arithmetic on the original arc lengths. -/
namespace DirectedFlowCutGap.MeasuredMandatoryMask

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_value arcFraction_stored)
open MeasuredCommonArcs (maskSupport mem_maskSupport)
open RationalNearUnitEdgeFamily (mandatory)

private def inspect {n : Nat} (A : Adjacency n) (w : Weights n) (total : Fraction) (e : Edge n) :
    Bool × Nat :=
  let threshold := BinaryRational.add BinaryRational.one (arcFraction A w e)
  let excluded := BinaryRational.le threshold.1 total
  (!excluded.1, threshold.2 + excluded.2 + 7)

private theorem inspect_value {n : Nat} (A : Adjacency n) (w : Weights n) (total : Fraction) (e : Edge n)
    (exact : (decode total).value = originalTotal A w) :
    (inspect A w total e).1 = true ↔ e ∈ mandatory A w := by
  let threshold := (BinaryRational.add BinaryRational.one (arcFraction A w e)).1
  have leave : (BinaryRational.le threshold total).1 = true ↔
      1 + originalWeight A w e ≤ originalTotal A w := by
    change (BinaryRational.le
      (BinaryRational.add BinaryRational.one (arcFraction A w e)).1 total).1 = true ↔ _
    rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
      BinaryRational.add_decode, RawNonnegativeRational.Code.value_add,
      BinaryRational.decode_one, RawNonnegativeRational.Code.value_one, arcFraction_value, exact]
  simp only [inspect, Bool.not_eq_true', ← Bool.not_eq_true, mandatory,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change (¬ (BinaryRational.le threshold total).1 = true) ↔ _
  rw [leave]
  exact not_le

private def inspectBudget (width totalWidth : Nat) : Nat :=
  4096 * (2 * width + totalWidth + 4)^2 + 7

private theorem inspect_paid {n width totalWidth : Nat} (A : Adjacency n) (w : Weights n)
    (total : Fraction) (e : Edge n) (one : 1 ≤ width)
    (fit : StoredBounded w[e.1.val][e.2.val] width) (totalFit : StoredBounded total totalWidth) :
    (inspect A w total e).2 ≤ inspectBudget width totalWidth := by
  let widthBound := 2 * width + totalWidth + 3
  let arc := arcFraction A w e
  have boolFit : StoredBounded BinaryRational.one width := ⟨one, one⟩
  have arcFit : StoredBounded arc width := arcFraction_stored A w e one fit
  have widen {f : Fraction} (fit : StoredBounded f width) : StoredBounded f widthBound :=
    BinaryFractionalWalkBounds.stored_mono fit (by unfold widthBound; omega)
  have thresh := BinaryRational.add_stored_bounded (BinaryFractionalRows.stored_raw_bound boolFit)
    (BinaryFractionalRows.stored_raw_bound arcFit)
  have threshFit : StoredBounded (BinaryRational.add BinaryRational.one arc).1 widthBound :=
    BinaryFractionalWalkBounds.stored_mono thresh (by unfold widthBound; omega)
  have paid := BinaryRational.add_charge (widen boolFit) (widen arcFit)
  have compared := BinaryRational.le_charge threshFit (BinaryFractionalWalkBounds.stored_mono
    totalFit (show totalWidth ≤ widthBound by unfold widthBound; omega))
  change (BinaryRational.add BinaryRational.one arc).2 +
    (BinaryRational.le (BinaryRational.add BinaryRational.one arc).1 total).2 + 7 ≤ _
  unfold inspectBudget
  change _ ≤ 4096 * (widthBound + 1)^2 + 7
  omega

private def layoutWork (n : Nat) : Nat := 20 * n * n + 12 * n + 8

def scan {n : Nat} (A : Adjacency n) (w : Weights n) (total : Fraction) : Adjacency n × Nat :=
  let cells := Vector.ofFn fun u => Vector.ofFn fun v => inspect A w total (u, v)
  let fees := (RetainedTapeInput.allPairs n).map fun e => cells[e.1.val][e.2.val].2
  (Vector.ofFn fun u => Vector.ofFn fun v => cells[u.val][v.val].1, fees.sum + layoutWork n)

def budget (n width totalWidth : Nat) : Nat :=
  n * n * inspectBudget width totalWidth + layoutWork n

theorem scan_spec {n width totalWidth : Nat} (A : Adjacency n) (w : Weights n) (total : Fraction)
    (exact : (decode total).value = originalTotal A w) (one : 1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (totalFit : StoredBounded total totalWidth) :
    maskSupport (scan A w total).1 = mandatory A w ∧ (scan A w total).2 ≤ budget n width totalWidth := by
  constructor
  · ext e
    rw [mem_maskSupport]
    simpa only [scan, Vector.getElem_ofFn, Fin.eta] using inspect_value A w total e exact
  · let fees := (RetainedTapeInput.allPairs n).map fun e => (inspect A w total (e.1, e.2)).2
    have each (fee : Nat) (member : fee ∈ fees) : fee ≤ inspectBudget width totalWidth := by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
      exact inspect_paid A w total (e.1, e.2) one (fit _) totalFit
    have amount : fees.length = n * n := by simp [fees, RetainedTapeInput.allPairs]
    have paid := List.sum_le_length_nsmul fees _ each
    rw [amount, nsmul_eq_mul] at paid
    simp only [scan, Vector.getElem_ofFn, Fin.eta]
    change fees.sum + layoutWork n ≤ n * n * inspectBudget width totalWidth + layoutWork n
    exact Nat.add_le_add_right paid (layoutWork n)

end DirectedFlowCutGap.MeasuredMandatoryMask
