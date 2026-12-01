import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.RationalMandatoryQuotaFamily

/-! Scan the original positive arcs and charge each reached singleton
threshold test. A zero original weight skips that test. -/
namespace DirectedFlowCutGap.MeasuredCommonArcs

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_stored arcFraction_value)

private def marker {n : ℕ} (e : Edge n) : Weights n :=
  Vector.ofFn fun u => Vector.ofFn fun v => if (u,v) = e then BinaryRational.one else BinaryRational.zero

private theorem marker_fits {n : ℕ} (e : Edge n) (u v : Fin n) :
    StoredBounded (marker e)[u.val][v.val] 1 := by
  simp only [marker,Vector.getElem_ofFn,Fin.eta]
  split
  · exact ⟨by decide,by decide⟩
  · exact BinaryFractionalWalkBounds.zero_stored

private def inspect {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) : Bool × ℕ :=
  let zero := BinaryRational.isZero (arcFraction A w e)
  if zero.1 then (false,zero.2+4)
  else
    let checked := ChargedThresholdPreservation.check A w (marker e)
    (checked.1,zero.2+checked.2+8)

private theorem inspect_value {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (inspect A w e).1 = true ↔ e ∈ RationalMandatoryQuotaFamily.common A w := by
  have isZero : (BinaryRational.isZero (arcFraction A w e)).1 = true ↔ originalWeight A w e = 0 := by
    rw [BinaryRational.isZero_decode,← RawNonnegativeRational.Code.value_eq_zero,arcFraction_value]
  rw [RationalMandatoryQuotaFamily.common,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  change (inspect A w e).1 = true ↔
    0 < originalWeight A w e ∧ (ChargedThresholdPreservation.check A w (marker e)).1 = true
  by_cases zero : (BinaryRational.isZero (arcFraction A w e)).1 = true
  · simp [inspect,zero,isZero.mp zero]
  · have positive : 0 < originalWeight A w e := pos_iff_ne_zero.mpr (fun h => zero (isZero.mpr h))
    simp [inspect,zero,positive]

private def arcBudget (n width : ℕ) : ℕ :=
  4*(width+1)+ChargedThresholdPreservation.budget n width 1+8

private theorem inspect_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n)
    (one : 1 ≤ width) (fit : ∀ f : Edge n, StoredBounded w[f.1.val][f.2.val] width) :
    (inspect A w e).2 ≤ arcBudget n width := by
  have tested := BinaryRational.isZero_charge (arcFraction_stored A w e one (fit e))
  have checked := ChargedThresholdPreservation.check_paid A w (marker e) (fun u v => fit (u,v)) (marker_fits e)
  unfold inspect arcBudget
  dsimp only
  split <;> dsimp only <;> omega

private def scanLabels {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Edge n) → List (Edge n) × ℕ
  | [] => ([],4)
  | e :: rest =>
    let checked := inspect A w e
    let next := scanLabels A w rest
    (if checked.1 then e::next.1 else next.1,checked.2+next.2+7)

private theorem scanLabels_spec {n width : ℕ} (A : Adjacency n) (w : Weights n) (labels : List (Edge n))
    (one : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (scanLabels A w labels).1 = labels.filter (fun e => (inspect A w e).1) ∧
      (scanLabels A w labels).2 ≤ labels.length*(arcBudget n width+7)+4 := by
  induction labels with
  | nil => simp [scanLabels]
  | cons e rest ih =>
    refine ⟨by simp only [scanLabels,List.filter_cons,ih.1],?_⟩
    have head := inspect_paid A w e one fit
    change (inspect A w e).2+(scanLabels A w rest).2+7 ≤ _
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def layoutWork (n : ℕ) : ℕ := 20*n*n+12*n+8

def scan {n : ℕ} (A : Adjacency n) (w : Weights n) : Finset (Edge n) × ℕ :=
  let selected := scanLabels A w (RetainedTapeInput.allPairs n)
  (selected.1.toFinset,selected.2+layoutWork n)

def budget (n width : ℕ) : ℕ := n*n*(arcBudget n width+7)+4+layoutWork n

theorem scan_spec {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (scan A w).1 = RationalMandatoryQuotaFamily.common A w ∧ (scan A w).2 ≤ budget n width := by
  have checked := scanLabels_spec A w (RetainedTapeInput.allPairs n) one fit
  refine ⟨?_,?_⟩
  · ext e
    simp only [scan,checked.1,List.mem_toFinset,List.mem_filter,RetainedTapeInput.mem_allPairs,true_and,inspect_value]
  · have count : (RetainedTapeInput.allPairs n).length = n*n := by simp [RetainedTapeInput.allPairs]
    have paid := checked.2
    rw [count] at paid
    exact Nat.add_le_add_right paid (layoutWork n)

/-- The support represented by a boolean matrix of selected arcs. -/
def maskSupport {n : ℕ} (mask : Adjacency n) : Finset (Edge n) :=
  Finset.univ.filter fun e => mask[e.1.val][e.2.val] = true

@[simp] theorem mem_maskSupport {n : ℕ} (mask : Adjacency n) (e : Edge n) :
    e ∈ maskSupport mask ↔ mask[e.1.val][e.2.val] = true := by
  simp [maskSupport]

private def maskCells {n : ℕ} (A : Adjacency n) (w : Weights n) :
    Vector (Vector (Bool × ℕ) n) n :=
  Vector.ofFn fun u => Vector.ofFn fun v => inspect A w (u,v)

/-- Store each inspection once and use indexed boolean membership in the next stage. -/
def scanMask {n : ℕ} (A : Adjacency n) (w : Weights n) : Adjacency n × ℕ :=
  let cells := maskCells A w
  let fees := (RetainedTapeInput.allPairs n).map fun e => cells[e.1.val][e.2.val].2
  (Vector.ofFn fun u => Vector.ofFn fun v => cells[u.val][v.val].1, fees.sum + layoutWork n)

theorem scanMask_spec {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    maskSupport (scanMask A w).1 = RationalMandatoryQuotaFamily.common A w ∧
      (scanMask A w).2 ≤ budget n width := by
  constructor
  · ext e
    rw [mem_maskSupport]
    simpa only [scanMask, maskCells, Vector.getElem_ofFn, Fin.eta] using inspect_value A w e
  · simp only [scanMask, maskCells, Vector.getElem_ofFn, Fin.eta]
    let fees := (RetainedTapeInput.allPairs n).map fun e => (inspect A w e).2
    have each (fee : ℕ) (member : fee ∈ fees) : fee ≤ arcBudget n width := by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
      exact inspect_paid A w e one fit
    have count : fees.length = n*n := by simp [fees, RetainedTapeInput.allPairs]
    have paid := List.sum_le_length_nsmul fees _ each
    rw [count, nsmul_eq_mul] at paid
    change fees.sum + layoutWork n ≤ budget n width
    unfold budget
    have extra := Nat.mul_le_mul_left (n*n) (Nat.le_add_right (arcBudget n width) 7)
    exact Nat.add_le_add_right (paid.trans (extra.trans (Nat.le_add_right _ 4))) _

end DirectedFlowCutGap.MeasuredCommonArcs
