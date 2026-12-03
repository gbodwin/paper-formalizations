import DirectedFlowCutGap.MeasuredCommonQuotaPreparation
import DirectedFlowCutGap.MeasuredNearUnitEdgePreparation
import DirectedFlowCutGap.BinaryVectorAccess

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

private def inspectFraction (length total : Fraction) : Bool × Nat :=
  let threshold := BinaryRational.add BinaryRational.one length
  let excluded := BinaryRational.le threshold.1 total
  (!excluded.1, threshold.2 + excluded.2 + 7)

private def inspect {n : Nat} (A : Adjacency n) (w : Weights n)
    (total : Fraction) (e : Edge n) : Bool × Nat :=
  inspectFraction (arcFraction A w e) total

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
  simp only [inspect, inspectFraction, Bool.not_eq_true', ← Bool.not_eq_true, mandatory,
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

private def scanWith {n : Nat} (entry : Edge n → Bool × Nat) : Adjacency n × Nat :=
  let cells := Vector.ofFn fun u => Vector.ofFn fun v => entry (u, v)
  let fees := (RetainedTapeInput.allPairs n).map fun e => cells[e.1.val][e.2.val].2
  (Vector.ofFn fun u => Vector.ofFn fun v => cells[u.val][v.val].1, fees.sum + layoutWork n)

def scan {n : Nat} (A : Adjacency n) (w : Weights n) (total : Fraction) : Adjacency n × Nat :=
  scanWith (inspect A w total)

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
    simpa only [scan, scanWith, Vector.getElem_ofFn, Fin.eta] using inspect_value A w total e exact
  · let fees := (RetainedTapeInput.allPairs n).map fun e => (inspect A w total (e.1, e.2)).2
    have each (fee : Nat) (member : fee ∈ fees) : fee ≤ inspectBudget width totalWidth := by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
      exact inspect_paid A w total (e.1, e.2) one (fit _) totalFit
    have amount : fees.length = n * n := by simp [fees, RetainedTapeInput.allPairs]
    have paid := List.sum_le_length_nsmul fees _ each
    rw [amount, nsmul_eq_mul] at paid
    simp only [scan, scanWith, Vector.getElem_ofFn, Fin.eta]
    change fees.sum + layoutWork n ≤ n * n * inspectBudget width totalWidth + layoutWork n
    exact Nat.add_le_add_right paid (layoutWork n)

private def readArc {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) : Fraction × Nat :=
  let present := BinaryVectorAccess.readMatrix A e.1 e.2
  if present.1 then
    let length := BinaryVectorAccess.readMatrix w e.1 e.2
    (length.1, present.2 + length.2 + 3)
  else
    (BinaryRational.zero, present.2 + 2)

private theorem readArc_spec {n width : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n)
    (dimension : n.size ≤ width) :
    (readArc A w e).1 = arcFraction A w e ∧
      (readArc A w e).2 ≤ 4 * BinaryVectorAccess.budget width + 3 := by
  have presence := BinaryVectorAccess.readMatrix_paid A e.1 e.2 dimension dimension
  have weight := BinaryVectorAccess.readMatrix_paid w e.1 e.2 dimension dimension
  unfold readArc
  dsimp only
  simp only [BinaryVectorAccess.readMatrix_value, arcFraction]
  split <;> simp only [true_and] <;> omega

private def inspectChecked {n : Nat} (A : Adjacency n) (w : Weights n)
    (total : Fraction) (e : Edge n) : Bool × Nat :=
  let length := readArc A w e
  let tested := inspectFraction length.1 total
  (tested.1, tested.2 + length.2)

def scanChecked {n : Nat} (A : Adjacency n) (w : Weights n) (total : Fraction) : Adjacency n × Nat :=
  scanWith (inspectChecked A w total)

def budgetChecked (n width totalWidth : Nat) : Nat :=
  n * n * (inspectBudget width totalWidth + 4 * BinaryVectorAccess.budget width + 3) + layoutWork n

theorem scan_checked_spec {n width totalWidth : Nat} (A : Adjacency n) (w : Weights n)
    (total : Fraction) (exact : (decode total).value = originalTotal A w) (one : 1 ≤ width)
    (dimension : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (totalFit : StoredBounded total totalWidth) :
    maskSupport (scanChecked A w total).1 = mandatory A w ∧
      (scanChecked A w total).2 ≤ budgetChecked n width totalWidth := by
  constructor
  · ext e
    rw [mem_maskSupport]
    simp only [scanChecked, scanWith, Vector.getElem_ofFn, Fin.eta, inspectChecked,
      (readArc_spec A w e dimension).1]
    exact inspect_value A w total e exact
  · let fees := (RetainedTapeInput.allPairs n).map fun e => (inspectChecked A w total (e.1, e.2)).2
    let cap := inspectBudget width totalWidth + 4 * BinaryVectorAccess.budget width + 3
    have each (fee : Nat) (member : fee ∈ fees) : fee ≤ cap := by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
      have read := readArc_spec A w e dimension
      have paid := inspect_paid A w total e one (fit e) totalFit
      simp only [inspectChecked, read.1]
      change (inspect A w total e).2 + (readArc A w e).2 ≤ cap
      dsimp only [cap]
      omega
    have amount : fees.length = n * n := by simp [fees, RetainedTapeInput.allPairs]
    have paid := List.sum_le_length_nsmul fees cap each
    rw [amount, nsmul_eq_mul] at paid
    simp only [scanChecked, scanWith, Vector.getElem_ofFn, Fin.eta]
    change fees.sum + layoutWork n ≤ n * n * cap + layoutWork n
    exact Nat.add_le_add_right paid (layoutWork n)

end DirectedFlowCutGap.MeasuredMandatoryMask
