import DirectedFlowCutGap.MeasuredCommonArcs

/-! Charged normalization of a support selected from the original graph.
The binary fractions may retain unreduced fields. Their decoded weights and
ordered quota cuts agree with the exact rational specification. -/
namespace DirectedFlowCutGap.MeasuredCommonQuotaPreparation

open scoped BigOperators NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalInstanceEdgeFactor (emptyCutAccepted emptyCutAccepted_iff)
open MeasuredCommonArcs (maskSupport mem_maskSupport)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_value arcFraction_stored
  arcMass arcMass_value arcMass_bounds)

private def layoutWork (n : ℕ) : ℕ := 24*n*n + 16*n + 16

private def restricted {n : ℕ} (w : Weights n) (mask : Adjacency n) : Weights n :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if mask[u.val][v.val] then w[u.val][v.val] else BinaryRational.zero

private theorem restricted_weight {n : ℕ} (A : Adjacency n) (w : Weights n)
    (mask : Adjacency n) (e : Edge n) :
    originalWeight A (restricted w mask) e =
      if e ∈ maskSupport mask then originalWeight A w e else 0 := by
  obtain ⟨u, v⟩ := e
  cases arc : A[u.val][v.val] <;> cases keep : mask[u.val][v.val] <;>
    simp [restricted, originalWeight, RationalEdgeDecomposition.weightQ,
      RationalEdgeThresholds.cost, BinaryFractionalWalkOracle.decodeCost, arc, keep]

private theorem restricted_fit {n width : ℕ} (w : Weights n) (mask : Adjacency n)
    (one : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    ∀ e : Edge n, StoredBounded (restricted w mask)[e.1.val][e.2.val] width := by
  intro e
  simp only [restricted, Vector.getElem_ofFn]
  split
  · exact fit e
  · exact BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored one

def massWidth (n width : ℕ) : ℕ := n*n*(width+1)+1

def mass {n : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n) : Fraction × ℕ :=
  let total := arcMass A (restricted w mask)
  (total.1, total.2 + layoutWork n)

theorem mass_value {n : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n) :
    (decode (mass A w mask).1).value = RationalMandatoryQuotaFamily.mass A w (maskSupport mask) := by
  simp only [mass, arcMass_value, originalTotal, RationalMandatoryQuotaFamily.mass, restricted_weight]
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp

theorem mass_bounds {n width : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n)
    (one : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    StoredBounded (mass A w mask).1 (massWidth n width) ∧
      (mass A w mask).2 ≤ BinaryFractionalRows.sumBound (n*n) width + layoutWork n := by
  have h := arcMass_bounds A (restricted w mask) one (restricted_fit w mask one fit)
  exact ⟨h.1, Nat.add_le_add_right h.2 _⟩

private def field {n : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n)
    (total : Fraction) (e : Edge n) : Fraction × ℕ :=
  if mask[e.1.val][e.2.val] then
    let ratio := BinaryRational.div (arcFraction A w e) total
    (ratio.1, ratio.2+4)
  else (BinaryRational.zero,4)

private def fieldBudget (width totalWidth : ℕ) : ℕ := 2048*(width+totalWidth+1)^2+4

private theorem field_bounds {n width totalWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (mask : Adjacency n) (total : Fraction) (e : Edge n) (one : 1 ≤ width)
    (fit : StoredBounded w[e.1.val][e.2.val] width) (totalFit : StoredBounded total totalWidth) :
    StoredBounded (field A w mask total e).1 (width+totalWidth+1) ∧
      (field A w mask total e).2 ≤ fieldBudget width totalWidth := by
  have arcFit := arcFraction_stored A w e one fit
  have paid := BinaryRational.div_charge
    (BinaryFractionalWalkBounds.stored_mono arcFit (Nat.le_add_right width totalWidth))
    (BinaryFractionalWalkBounds.stored_mono totalFit (Nat.le_add_left totalWidth width))
  unfold field
  split
  · exact ⟨BinaryRational.div_stored_bounded (BinaryFractionalRows.stored_raw_bound arcFit)
      (BinaryFractionalRows.stored_raw_bound totalFit), Nat.add_le_add_right paid _⟩
  · exact ⟨BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored (by omega),
      Nat.le_add_left 4 _⟩

private def fieldTable {n : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n)
    (total : Fraction) : Vector (Vector (Fraction × ℕ) n) n :=
  Vector.ofFn fun u => Vector.ofFn fun v => field A w mask total (u,v)

def normalized {n : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n)
    (total : Fraction) : Weights n × ℕ :=
  let cells := fieldTable A w mask total
  let fees := (RetainedTapeInput.allPairs n).map fun e => cells[e.1.val][e.2.val].2
  (Vector.ofFn fun u => Vector.ofFn fun v => cells[u.val][v.val].1, fees.sum + layoutWork n)

def normalizeBudget (n width totalWidth : ℕ) : ℕ := n*n*fieldBudget width totalWidth + layoutWork n

theorem normalized_weights {n : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n)
    (total : Fraction) (correct : (decode total).value = RationalMandatoryQuotaFamily.mass A w (maskSupport mask)) :
    weights (normalized A w mask total).1 = weights (RationalMandatoryQuotaFamily.normalize A w (maskSupport mask)) := by
  funext e
  obtain ⟨u, v⟩ := e
  by_cases keep : mask[u.val][v.val] = true
  · have selected : (u,v) ∈ maskSupport mask := (mem_maskSupport mask (u,v)).mpr keep
    simp only [weights, RationalEdgeThresholds.cost, BinaryFractionalWalkOracle.decodeCost,
      normalized, fieldTable, Vector.getElem_ofFn, Fin.eta, field, keep, ite_true,
      RationalMandatoryQuotaFamily.normalize, selected, BinaryRawRational.encode_eq,
      BinaryRationalCeiling.decode_ofCode, RawNonnegativeRational.Code.value_ofNNRat,
      BinaryRational.div_decode, RawNonnegativeRational.Code.value_div, arcFraction_value, correct]
  · have selected : (u,v) ∉ maskSupport mask := fun member => keep ((mem_maskSupport mask (u,v)).mp member)
    simp only [weights, RationalEdgeThresholds.cost, BinaryFractionalWalkOracle.decodeCost,
      normalized, fieldTable, Vector.getElem_ofFn, Fin.eta, field, keep, Bool.false_eq_true, ite_false,
      RationalMandatoryQuotaFamily.normalize, selected]

theorem normalized_bounds {n width totalWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (mask : Adjacency n) (total : Fraction) (one : 1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (totalFit : StoredBounded total totalWidth) :
    (∀ e : Edge n, StoredBounded (normalized A w mask total).1[e.1.val][e.2.val] (width+totalWidth+1)) ∧
      (normalized A w mask total).2 ≤ normalizeBudget n width totalWidth := by
  have row (e : Edge n) := field_bounds A w mask total e one (fit e) totalFit
  refine ⟨fun e => by simpa only [normalized, fieldTable, Vector.getElem_ofFn, Fin.eta] using (row e).1, ?_⟩
  simp only [normalized, fieldTable, Vector.getElem_ofFn, Fin.eta, normalizeBudget]
  let fees := (RetainedTapeInput.allPairs n).map fun e => (field A w mask total e).2
  have each (fee : ℕ) (member : fee ∈ fees) : fee ≤ fieldBudget width totalWidth := by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
    exact (row e).2
  have count : fees.length = n*n := by simp [fees, RetainedTapeInput.allPairs]
  have paid := List.sum_le_length_nsmul fees _ each
  rw [count, nsmul_eq_mul] at paid
  exact Nat.add_le_add_right paid _

private theorem originalWeight_congr {n : ℕ} (A : Adjacency n) {q r : Weights n}
    (same : weights q = weights r) (e : Edge n) : originalWeight A q e = originalWeight A r e := by
  have cast : (originalWeight A q e : ℝ≥0) = (originalWeight A r e : ℝ≥0) := by
    simp only [originalWeight_eq, same]
  exact_mod_cast cast

private theorem cuts_congr {n : ℕ} (A : Adjacency n) {q r : Weights n}
    (same : weights q = weights r) : RationalUnitBudgetEdgeFamily.cuts A q = RationalUnitBudgetEdgeFamily.cuts A r := by
  have empty : emptyCutAccepted A q = emptyCutAccepted A r := by
    apply Bool.eq_iff_iff.mpr
    simp only [emptyCutAccepted_iff, same]
  have quota : RationalUnitBudgetEdgeFamily.quota A q = RationalUnitBudgetEdgeFamily.quota A r := by
    funext e
    simp only [RationalUnitBudgetEdgeFamily.quota, originalWeight_congr A same e]
  unfold RationalUnitBudgetEdgeFamily.cuts RationalUnitBudgetEdgeFamily.quotaCuts
  rw [empty, quota]

private def half : Fraction := ⟨[true], [false,true], by decide⟩

private theorem half_value : (decode half).value = 1/2 := by
  norm_num [half, decode, RawNonnegativeRational.Code.value, BinaryArithmetic.value]

private theorem le_value (a b : Fraction) :
    (BinaryRational.le a b).1 = true ↔ (decode a).value ≤ (decode b).value := by
  simp only [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true]

private def guardBudget (n width : ℕ) : ℕ := 2048*(massWidth n width+2)^2

private theorem guard_paid {n width : ℕ} {test total : Fraction}
    (testFit : StoredBounded test 2) (totalFit : StoredBounded total (massWidth n width)) :
    (BinaryRational.le test total).2 ≤ guardBudget n width := by
  have widthPos : 1 ≤ massWidth n width := Nat.le_add_left 1 _
  have testWide := BinaryFractionalWalkBounds.stored_mono testFit
    (show 2 ≤ massWidth n width+1 by omega)
  have totalWide := BinaryFractionalWalkBounds.stored_mono totalFit (Nat.le_add_right _ 1)
  exact BinaryRational.le_charge testWide totalWide

private def normalizedWidth (n width : ℕ) : ℕ := width + massWidth n width + 1

private def onMask {n : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n) :
    Option (List (Finset (Edge n))) × ℕ :=
  let selected := mass A w mask
  let check := BinaryRational.le half selected.1
  let measured := selected.2 + check.2
  if check.1 then
    let fields := normalized A w mask selected.1
    let family := MeasuredUnitBudgetPreparation.prepare A fields.1
    (family.1, measured + fields.2 + family.2 + 8)
  else (none, measured + 4)

private def onMaskBudget (n width : ℕ) : ℕ :=
  BinaryFractionalRows.sumBound (n*n) width + layoutWork n + guardBudget n width +
    normalizeBudget n width (massWidth n width) +
    MeasuredUnitBudgetPreparation.budget n (normalizedWidth n width) + 8

private theorem onMask_spec {n width : ℕ} (A : Adjacency n) (w : Weights n) (mask : Adjacency n)
    (pos : 0 < n) (one : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (onMask A w mask).1 =
      (if (1/2 : ℚ≥0) ≤ RationalMandatoryQuotaFamily.mass A w (maskSupport mask)
        then some (RationalMandatoryQuotaFamily.cuts A w (maskSupport mask)) else none) ∧
    (onMask A w mask).2 ≤ onMaskBudget n width := by
  let selected := mass A w mask
  let fields := normalized A w mask selected.1
  let unit := MeasuredUnitBudgetPreparation.prepare A fields.1
  have hMass := mass_bounds A w mask one fit
  have hGuard := guard_paid (test := half) (n := n) (width := width)
    (show StoredBounded half 2 from ⟨by decide, by decide⟩) hMass.1
  have hFields := normalized_bounds A w mask selected.1 one fit hMass.1
  have wide : width ≤ normalizedWidth n width := by unfold normalizedWidth; omega
  have hUnit := MeasuredUnitBudgetPreparation.prepare_spec A fields.1 (one.trans wide)
    (size.trans wide) hFields.1
  have accepted : (BinaryRational.le half selected.1).1 = true ↔
      (1/2 : ℚ≥0) ≤ RationalMandatoryQuotaFamily.mass A w (maskSupport mask) := by
    rw [le_value, half_value, mass_value]
  let checking := BinaryRational.le half selected.1
  have expanded : onMask A w mask =
      if checking.1 then (unit.1, selected.2+checking.2+fields.2+unit.2+8)
      else (none, selected.2+checking.2+4) := rfl
  have paid : selected.2 ≤ BinaryFractionalRows.sumBound (n*n) width+layoutWork n := hMass.2
  have checkPaid : checking.2 ≤ guardBudget n width := hGuard
  rw [expanded]
  by_cases actual : checking.1 = true
  · have enough := accepted.mp actual
    have positive : 0 < RationalMandatoryQuotaFamily.mass A w (maskSupport mask) :=
      (by norm_num : (0 : ℚ≥0) < 1/2).trans_le enough
    have same := normalized_weights A w mask selected.1 (mass_value A w mask)
    have unitTotal : originalTotal A fields.1 = 1 := by
      calc
        _ = originalTotal A (RationalMandatoryQuotaFamily.normalize A w (maskSupport mask)) :=
          Finset.sum_congr rfl fun e _ => originalWeight_congr A same e
        _ = 1 := RationalMandatoryQuotaFamily.normalize_total A w _ positive
    have unitResult : unit.1 = some (RationalMandatoryQuotaFamily.cuts A w (maskSupport mask)) := by
      have result := hUnit.1
      rw [ite_eq_left ⟨pos,unitTotal⟩, cuts_congr A same] at result
      exact result
    rw [ite_eq_left actual, ite_eq_left enough]
    refine ⟨unitResult, ?_⟩
    have fieldsPaid : fields.2 ≤ normalizeBudget n width (massWidth n width) := hFields.2
    have unitPaid : unit.2 ≤ MeasuredUnitBudgetPreparation.budget n (normalizedWidth n width) := hUnit.2
    change selected.2+checking.2+fields.2+unit.2+8 ≤ onMaskBudget n width
    unfold onMaskBudget
    omega
  · have lacks : ¬ (1/2 : ℚ≥0) ≤ RationalMandatoryQuotaFamily.mass A w (maskSupport mask) :=
      fun enough => actual (accepted.mpr enough)
    rw [ite_eq_right actual, ite_eq_right lacks]
    refine ⟨rfl, ?_⟩
    change selected.2+checking.2+4 ≤ onMaskBudget n width
    unfold onMaskBudget
    omega

/-- Check the original-weight guard, scan common arcs, and normalize only on
the accepted branch. The result has the same cut order as the rational selector. -/
def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × ℕ :=
  if 2 ≤ n then
    let total := arcMass A w
    let original := BinaryRational.le BinaryRational.one total.1
    let first := total.2 + original.2 + layoutWork n
    if original.1 then
      let mask := MeasuredCommonArcs.scanMask A w
      let cuts := onMask A w mask.1
      (cuts.1, first + mask.2 + cuts.2 + 8)
    else (none, first + 4)
  else (none,4)

def budget (n width : ℕ) : ℕ :=
  BinaryFractionalRows.sumBound (n*n) width + guardBudget n width + layoutWork n +
    MeasuredCommonArcs.budget n width + onMaskBudget n width + 8

theorem prepare_spec {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).1 = RationalMandatoryQuotaFamily.select A w ∧
      (prepare A w).2 ≤ budget n width := by
  let total := arcMass A w
  let mask := MeasuredCommonArcs.scanMask A w
  let original := BinaryRational.le BinaryRational.one total.1
  let fee := total.2+original.2+layoutWork n
  let cuts := onMask A w mask.1
  have hTotal := arcMass_bounds A w one fit
  have hGuard := guard_paid (test := BinaryRational.one) (n := n) (width := width)
    (show StoredBounded BinaryRational.one 2 from ⟨by decide, by decide⟩) hTotal.1
  have hScan := MeasuredCommonArcs.scanMask_spec A w one fit
  have guard : original.1 = true ↔ 1 ≤ originalTotal A w := by
    change (BinaryRational.le BinaryRational.one total.1).1 = true ↔ _
    rw [le_value, BinaryRational.decode_one, RawNonnegativeRational.Code.value_one, arcMass_value]
  have expanded : prepare A w = if 2 ≤ n then
      if original.1 then (cuts.1, fee+mask.2+cuts.2+8) else (none, fee+4)
    else (none,4) := rfl
  have feePaid : fee ≤ BinaryFractionalRows.sumBound (n*n) width + guardBudget n width + layoutWork n :=
    Nat.add_le_add_right (Nat.add_le_add hTotal.2 hGuard) _
  rw [expanded]
  by_cases hn : 2 ≤ n
  · have hCuts := onMask_spec A w mask.1 (by omega) one size fit
    rw [ite_eq_left hn]
    by_cases test : original.1 = true
    · have enough := guard.mp test
      rw [ite_eq_left test]
      refine ⟨?_, ?_⟩
      · change (onMask A w mask.1).1 = _
        have admissible : 2 ≤ n ∧ 1 ≤ originalTotal A w := ⟨hn,enough⟩
        rw [hCuts.1, show maskSupport mask.1 = _ from hScan.1,
          RationalMandatoryQuotaFamily.select, ite_eq_left admissible]
      · have scanPaid : mask.2 ≤ MeasuredCommonArcs.budget n width := hScan.2
        have cutsPaid : cuts.2 ≤ onMaskBudget n width := hCuts.2
        change fee+mask.2+cuts.2+8 ≤ budget n width
        unfold budget
        omega
    · have small : ¬ (2 ≤ n ∧ 1 ≤ originalTotal A w) := fun h => test (guard.mpr h.2)
      rw [ite_eq_right test, RationalMandatoryQuotaFamily.select, ite_eq_right small]
      refine ⟨rfl, ?_⟩
      change fee+4 ≤ budget n width
      unfold budget
      omega
  · have small : ¬ (2 ≤ n ∧ 1 ≤ originalTotal A w) := fun h => hn h.1
    rw [ite_eq_right hn, RationalMandatoryQuotaFamily.select, ite_eq_right small]
    refine ⟨rfl, ?_⟩
    change 4 ≤ budget n width
    unfold budget
    exact (show 4 ≤ 8 by decide).trans (Nat.le_add_left _ _)

theorem prepare_sound {n : ℕ} (A : Adjacency n) (w : Weights n)
    {width : ℕ} (one : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    {cuts : List (Finset (Edge n))} (accepted : (prepare A w).1 = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ 2*n ∧
    (∀ cut ∈ cuts, RationalEdgeDecomposition.Good A w cut) ∧
    ∀ e, (cuts.countP (fun cut => decide (e ∈ cut)) : ℝ)/(cuts.length : ℝ) ≤
      4*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n
        (totalEdgeWeight (BinaryFractionalWalkOracle.graph A) (weights w)) : ℝ) := by
  rw [(prepare_spec A w one size fit).1] at accepted
  exact RationalMandatoryQuotaFamily.select_spec A w accepted

end DirectedFlowCutGap.MeasuredCommonQuotaPreparation
