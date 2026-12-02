import DirectedFlowCutGap.MeasuredMandatoryMask
import DirectedFlowCutGap.PaidMaskCount
import DirectedFlowCutGap.BinarySurplusGuard
import DirectedFlowCutGap.NormalizedSurplusQuotaWire

/-! Prepare original surplus quotas with an explicitly verified and
metered guard supplied by the caller. -/
namespace DirectedFlowCutGap.MeasuredSurplusWithGuard

open scoped BigOperators NNReal NNRat
open BinaryArithmetic (Bits value lessEqual lessEqual_spec)
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal)
open RationalExactEdgeOracle (Edge)
open MeasuredUnitBudgetPreparation (arcMass arcMass_bounds arcMass_value)
open RationalNearUnitEdgeFamily (mandatory)
open MeasuredCommonArcs (maskSupport)
open MeasuredCommonQuotaPreparation (massWidth mass mass_value mass_bounds
  normalized normalized_weights normalized_bounds normalizeBudget)
open NormalizedSurplusQuota (cuts)

private def quarter : Fraction := ⟨[true], [false, false, true], by decide⟩

private theorem quarter_value : (decode quarter).value = (1/4 : ℚ≥0) := by rfl

def prepareWith {n : Nat} (A : Adjacency n) (w : Weights n)
    (check : Bits → Bits → Fraction → Bool × Nat) : Option (List (Finset (Edge n))) × Nat :=
  let vertices := BinaryNaturalView.encode n
  let total := arcMass A w
  let support := MeasuredMandatoryMask.scan A w total.1
  let count := PaidMaskCount.run support.1
  let guard := check vertices.1 count.1 total.1
  let initial := vertices.2 + total.2 + support.2 + count.2 + guard.2
  if guard.1 then
    let selected := mass A w support.1
    let sufficient := BinaryRational.le quarter selected.1
    let small := lessEqual count.1 vertices.1
    let inspected := initial + selected.2 + sufficient.2 + small.2
    if sufficient.1 && small.1 then
      let fields := normalized A w support.1 selected.1
      let quotas := MeasuredUnitBudgetFamily.build vertices.1 A fields.1
      (some quotas.1, inspected + fields.2 + quotas.2 + 12)
    else (some [∅], inspected + 8)
  else (none, initial + 4)

private def normalizedWidth (n width : Nat) : Nat := width + massWidth n width + 1

def budgetWith (n width guardBudget : Nat) : Nat :=
  16 * (width + 1)^2 + BinaryFractionalRows.sumBound (n*n) width +
    MeasuredMandatoryMask.budget n width (massWidth n width) + PaidMaskCount.budget n +
    guardBudget +
    BinaryFractionalRows.sumBound (n*n) width + (24*n*n+16*n+16) +
    2048 * (massWidth n width + 3)^2 + 17 * (n*n + width + 1) +
    normalizeBudget n width (massWidth n width) +
    MeasuredUnitBudgetFamily.scanBudget (normalizedWidth n width) (n*n) (2*n) + 12

theorem prepareWith_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (check : Bits → Bits → Fraction → Bool × Nat) (accept : Prop) [Decidable accept]
    (guardBudget : Nat) (one : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (control :
      let vertices := BinaryNaturalView.encode n
      let total := arcMass A w
      let support := MeasuredMandatoryMask.scan A w total.1
      let count := PaidMaskCount.run support.1
      ((check vertices.1 count.1 total.1).1 = true ↔ accept) ∧
        (check vertices.1 count.1 total.1).2 ≤ guardBudget)
    (horizon : accept → (cuts A w).length ≤ 2*n) :
    (prepareWith A w check).1 = (if accept then some (cuts A w) else none) ∧
      (prepareWith A w check).2 ≤ budgetWith n width guardBudget := by
  let vertices := BinaryNaturalView.encode n
  let total := arcMass A w
  let support := MeasuredMandatoryMask.scan A w total.1
  let count := PaidMaskCount.run support.1
  let guard := check vertices.1 count.1 total.1
  let selected := mass A w support.1
  let sufficient := BinaryRational.le quarter selected.1
  let small := lessEqual count.1 vertices.1
  let fields := normalized A w support.1 selected.1
  let quotas := MeasuredUnitBudgetFamily.build vertices.1 A fields.1
  let initial := vertices.2 + total.2 + support.2 + count.2 + guard.2
  let inspected := initial + selected.2 + sufficient.2 + small.2
  have numeric : value vertices.1 = n := BinaryNaturalView.encode_value n
  have sized : vertices.1.length ≤ width := by
    simpa only [vertices, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using size
  have verticesPaid : vertices.2 ≤ 16 * (width + 1)^2 :=
    (BinaryNaturalView.encode_paid n).trans (by gcongr)
  obtain ⟨totalFit, totalPaid⟩ := arcMass_bounds A w one fit
  change StoredBounded total.1 (massWidth n width) at totalFit
  change total.2 ≤ BinaryFractionalRows.sumBound (n*n) width at totalPaid
  have correct : (decode total.1).value = originalTotal A w := arcMass_value A w
  obtain ⟨supportExact, supportPaid⟩ := MeasuredMandatoryMask.scan_spec A w total.1 correct one fit totalFit
  change maskSupport support.1 = mandatory A w at supportExact
  obtain ⟨countExact, countFit, countPaid⟩ := PaidMaskCount.run_spec support.1
  change value count.1 = (maskSupport support.1).card at countExact
  rw [supportExact] at countExact
  change support.2 ≤ MeasuredMandatoryMask.budget n width (massWidth n width) at supportPaid
  change count.2 ≤ PaidMaskCount.budget n at countPaid
  have accepted : guard.1 = true ↔ accept := control.1
  have guardPaid : guard.2 ≤ guardBudget := control.2
  have expanded : prepareWith A w check =
      if guard.1 then
        if sufficient.1 && small.1 then (some quotas.1, inspected + fields.2 + quotas.2 + 12)
        else (some [∅], inspected + 8)
      else (none, initial + 4) := rfl
  rw [expanded]
  by_cases inside : accept
  · rw [ite_eq_left (accepted.mpr inside), ite_eq_left inside]
    obtain ⟨massFit, massPaid⟩ := mass_bounds A w support.1 one fit
    have massGood : sufficient.1 = true ↔ (1/4 : ℚ≥0) ≤ RationalMandatoryQuotaFamily.mass A w (mandatory A w) := by
      unfold sufficient selected
      rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, quarter_value, mass_value, supportExact]
    have countGood : small.1 = true ↔ (mandatory A w).card ≤ n := by
      unfold small
      rw [(lessEqual_spec _ _).1, countExact, numeric]
    have enough : (sufficient.1 && small.1) = true ↔
        (1/4 : ℚ≥0) ≤ RationalMandatoryQuotaFamily.mass A w (mandatory A w) ∧ (mandatory A w).card ≤ n := by
      simp only [Bool.and_eq_true, massGood, countGood]
    have massTestPaid : sufficient.2 ≤ 2048 * (massWidth n width + 3)^2 := by
      have base : StoredBounded quarter 3 := ⟨by decide, by decide⟩
      have left := BinaryFractionalWalkBounds.stored_mono base (show 3 ≤ massWidth n width + 2 by
        unfold massWidth; omega)
      have right := BinaryFractionalWalkBounds.stored_mono massFit (Nat.le_add_right _ 2)
      exact BinaryRational.le_charge left right
    have countTestPaid : small.2 ≤ 17 * (n*n + width + 1) := by
      have bound : max count.1.length vertices.1.length ≤ n*n + width :=
        max_le (countFit.trans (Nat.le_add_right _ _)) (sized.trans (Nat.le_add_left _ _))
      exact (lessEqual_spec _ _).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound 1))
    by_cases pass : (1/4 : ℚ≥0) ≤ RationalMandatoryQuotaFamily.mass A w (mandatory A w) ∧ (mandatory A w).card ≤ n
    · rw [ite_eq_left (enough.mpr pass)]
      have cast := normalized_weights A w support.1 selected.1 (mass_value A w support.1)
      rw [supportExact] at cast
      change weights fields.1 = weights (RationalMandatoryQuotaFamily.normalize A w (mandatory A w)) at cast
      have pointwise (e : Edge n) : originalWeight A fields.1 e =
          originalWeight A (RationalMandatoryQuotaFamily.normalize A w (mandatory A w)) e := by
        have equal : (originalWeight A fields.1 e : ℝ≥0) =
            (originalWeight A (RationalMandatoryQuotaFamily.normalize A w (mandatory A w)) e : ℝ≥0) := by
          simp only [originalWeight_eq, cast]
        exact_mod_cast equal
      obtain ⟨fieldFit, fieldsPaid⟩ := normalized_bounds A w support.1 selected.1 one fit massFit
      have vertexWide : vertices.1.length ≤ normalizedWidth n width := sized.trans (by unfold normalizedWidth; omega)
      obtain ⟨ordered, quotaPaid⟩ := MeasuredUnitBudgetFamily.scan_spec vertices.1 numeric A fields.1
        (RetainedTapeInput.allPairs n) vertexWide (fun e _ => fieldFit e)
      have matched : quotas.1 = cuts A w := by
        rw [cuts, ite_eq_left pass]
        unfold quotas MeasuredUnitBudgetFamily.build
        rw [ordered]
        unfold RationalUnitBudgetEdgeFamily.quotaCuts
        apply congrArg (List.flatMap · (RetainedTapeInput.allPairs n))
        funext e
        simp only [RationalUnitBudgetEdgeFamily.quota, pointwise e]
      have length : (RetainedTapeInput.allPairs n).length = n*n := by simp [RetainedTapeInput.allPairs]
      rw [length] at quotaPaid
      change quotas.2 ≤ MeasuredUnitBudgetFamily.scanBudget (normalizedWidth n width) (n*n) quotas.1.length at quotaPaid
      have cap := horizon inside
      have capped : quotas.2 ≤ MeasuredUnitBudgetFamily.scanBudget (normalizedWidth n width) (n*n) (2*n) :=
        quotaPaid.trans (by unfold MeasuredUnitBudgetFamily.scanBudget; gcongr; rwa [matched])
      refine ⟨congrArg some matched, ?_⟩
      change inspected + fields.2 + quotas.2 + 12 ≤ budgetWith n width guardBudget
      change fields.2 ≤ normalizeBudget n width (massWidth n width) at fieldsPaid
      change selected.2 ≤ BinaryFractionalRows.sumBound (n*n) width + (24*n*n+16*n+16) at massPaid
      unfold inspected initial budgetWith
      omega
    · rw [ite_eq_right (fun yes => pass (enough.mp yes))]
      refine ⟨by simp only [cuts, ite_eq_right pass], ?_⟩
      change inspected + 8 ≤ budgetWith n width guardBudget
      change selected.2 ≤ BinaryFractionalRows.sumBound (n*n) width + (24*n*n+16*n+16) at massPaid
      unfold inspected initial budgetWith
      omega
  · rw [ite_eq_right (fun yes => inside (accepted.mp yes)), ite_eq_right inside]
    refine ⟨rfl, ?_⟩
    change initial + 4 ≤ budgetWith n width guardBudget
    unfold initial budgetWith
    omega

end DirectedFlowCutGap.MeasuredSurplusWithGuard
