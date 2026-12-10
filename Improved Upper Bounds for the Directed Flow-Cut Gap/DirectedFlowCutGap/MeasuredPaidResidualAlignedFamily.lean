import DirectedFlowCutGap.PaidResidualAlignedFamily
import DirectedFlowCutGap.MeasuredGroupedAlignedFamily

/-! Charge the paid-edge scan and the retained graph's aligned cut construction
using the certified allowance from the original graph. -/
namespace DirectedFlowCutGap.MeasuredPaidResidualAlignedFamily

open scoped NNReal
open BinaryArithmetic (Bits value value_lt)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal)

private def joinBudget (n : Nat) := 8*n*n+2

/-- Visit every original pair once, with membership charged as a retained-cell
primitive, before projecting the joined mask back to a cut. -/
private def liftRow {n : Nat} (paid : Adjacency n) (cut : Finset (Edge n)) : Finset (Edge n) × Nat :=
  let joined : Adjacency n := Vector.ofFn fun u => Vector.ofFn fun v =>
    decide ((u,v) ∈ cut) || paid[u.val][v.val]
  (MeasuredCommonArcs.maskSupport joined, joinBudget n)

private theorem liftRow_value {n : Nat} (paid : Adjacency n) (cut : Finset (Edge n)) :
    (liftRow paid cut).1 = cut ∪ MeasuredCommonArcs.maskSupport paid := by
  ext e
  simp only [liftRow, MeasuredCommonArcs.mem_maskSupport, Vector.getElem_ofFn, Fin.eta,
    Prod.eta, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]

private def liftRows {n : Nat} (paid : Adjacency n) : List (Finset (Edge n)) → List (Finset (Edge n)) × Nat
  | [] => ([],1)
  | X::xs =>
    let head := liftRow paid X
    let tail := liftRows paid xs
    (head.1::tail.1, head.2+tail.2+2)

private theorem liftRows_spec {n : Nat} (paid : Adjacency n) (rows : List (Finset (Edge n))) :
    (liftRows paid rows).1 = rows.map (fun X => X ∪ MeasuredCommonArcs.maskSupport paid) ∧
      (liftRows paid rows).2 = rows.length*(joinBudget n+2)+1 := by
  induction rows with
  | nil => simp [liftRows]
  | cons X xs ih =>
    constructor
    · simp only [liftRows, liftRow_value, ih.1, List.map_cons]
    · simp only [liftRows, liftRow, ih.2, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private def retainedData {n : Nat} (retained : Adjacency n)
    (period : Bits) (H : Nat) (periodEq : H = value period) (positive : 0 < value period)
    (entries : Vector (Vector MeasuredDistanceCoordinates.Entry n) n) :
    MeasuredDistanceCoordinates.Retained n :=
  ⟨retained,period,H,periodEq,positive,entries⟩

def run {n : Nat} (A : Adjacency n) (w : Weights n)
    (period : Bits) (H : Nat) (periodEq : H = value period) (positive : 0 < value period) :
    Option (List (Finset (Edge n))) × Nat :=
  let factor := MeasuredCertifiedPaidFactor.prepare A w
  let paid := RationalFactorTunedResidual.paidMaskWork A w factor.1.1
  let table := MeasuredDistanceCoordinates.build paid.1.2 w period
  let data := retainedData paid.1.2 period H periodEq positive table.1
  let checked := MeasuredGroupedAlignedFamily.checkedFamilyAtOriginal data A w
  let work := factor.2+paid.2+table.2+checked.2
  match checked.1 with
  | none => (none,work+1)
  | some rows =>
    let lifted := liftRows paid.1.1 rows
    (some lifted.1,work+lifted.2+1)

private theorem factor_fits {n : Nat} (A : Adjacency n) (w : Weights n) :
    (MeasuredCertifiedPaidFactor.prepare A w).1.1 ≤ n := by
  rw [MeasuredCertifiedPaidFactor.prepare_value]
  exact (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
    ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))

set_option maxHeartbeats 1000000 in
theorem run_value {n width : Nat} (A : Adjacency n) (w : Weights n)
    (period : Bits) (H : Nat) (periodEq : H = value period) (positive : 0 < value period)
    (originalPeriod : value period = RationalComputedPotential.period w)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (run A w period H periodEq positive).1 = PaidResidualAlignedFamily.build A w := by
  let factor := MeasuredCertifiedPaidFactor.prepare A w
  let paid := RationalFactorTunedResidual.paidMaskWork A w factor.1.1
  let table := MeasuredDistanceCoordinates.build paid.1.2 w period
  let data := retainedData paid.1.2 period H periodEq positive table.1
  let checked := MeasuredGroupedAlignedFamily.checkedFamilyAtOriginal data A w
  let work := factor.2+paid.2+table.2+checked.2
  have guarded := MeasuredGroupedAlignedFamily.checkedFamilyAtOriginal_value data A w originalPeriod rfl
  obtain ⟨mask,residual,_⟩ := RationalFactorTunedResidual.paidMaskWork_spec A w (factor_fits A w) weightsFit
  change MeasuredCommonArcs.maskSupport paid.1.1 = RationalFactorTunedResidual.paidEdges A w factor.1.1 at mask
  change paid.1.2 = HeavyResidualSurplusQuota.remove A (RationalFactorTunedResidual.paidEdges A w factor.1.1) at residual
  have factorValue : factor.1.1 = RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) :=
    congrArg Prod.fst (MeasuredCertifiedPaidFactor.prepare_value A w)
  have refines :
      (MeasuredGroupedAlignedFamily.checkedFamilyAtOriginal data A w).1 =
        DistancePotentialCover.Grouped.checkedAlignedAtOriginal
          (HeavyResidualSurplusQuota.remove A
            (RationalFactorTunedResidual.paidEdges A w (RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w))))
          A w := by
    change checked.1 = DistancePotentialCover.Grouped.checkedAlignedAtOriginal paid.1.2 A w at guarded
    simpa only [residual,factorValue] using guarded
  have projected : (run A w period H periodEq positive).1 = checked.1.map
        (fun rows => rows.map (fun X => X ∪ MeasuredCommonArcs.maskSupport paid.1.1)) := by
    change (match checked.1 with
      | none => (none,work+1)
      | some rows => (some (liftRows paid.1.1 rows).1,work+(liftRows paid.1.1 rows).2+1)).1 = _
    cases checked.1 with
    | none => rfl
    | some rows => simp only [Option.map_some,(liftRows_spec paid.1.1 rows).1]
  rw [projected, show checked.1 = _ from refines, mask, factorValue, PaidResidualAlignedFamily.build]

def budget (n width : Nat) : Nat :=
  MeasuredCertifiedPaidFactor.budget n width + RationalFactorTunedResidual.paidMaskWorkBudget n width +
    MeasuredDistanceCoordinates.buildBudget n width width + MeasuredGroupedAlignedFamily.checkedBudget n n width +
    (n+1)*(joinBudget n+2)+2

set_option maxHeartbeats 600000 in
theorem run_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (period : Bits) (H : Nat) (periodEq : H = value period) (positive : 0 < value period)
    (originalPeriod : value period = RationalComputedPotential.period w)
    (widthEnough : 4 ≤ width) (periodFit : period.length ≤ width)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (run A w period H periodEq positive).2 ≤ budget n width := by
  let factor := MeasuredCertifiedPaidFactor.prepare A w
  let paid := RationalFactorTunedResidual.paidMaskWork A w factor.1.1
  let table := MeasuredDistanceCoordinates.build paid.1.2 w period
  let data := retainedData paid.1.2 period H periodEq positive table.1
  let checked := MeasuredGroupedAlignedFamily.checkedFamilyAtOriginal data A w
  let work := factor.2+paid.2+table.2+checked.2
  have classify := MeasuredCertifiedPaidFactor.prepare_paid A w (by omega : 1 ≤ width) weightsFit
  have scan := (RationalFactorTunedResidual.paidMaskWork_spec A w (factor_fits A w) weightsFit).2.2
  have distances := MeasuredDistanceCoordinates.build_paid_width paid.1.2 w period weightsFit periodFit
  have fits (s t : Fin n) : ((data.entries.get s).get t).2.size ≤ width :=
    (Nat.size_le_size (MeasuredDistanceCoordinates.build_coordinate_le paid.1.2 w period s t)).trans
      ((Nat.size_le.mpr (value_lt period)).trans periodFit)
  have groups := MeasuredThresholdSignatures.groupCount_le (fun s t => ((data.entries.get s).get t).1)
  have guarded := (MeasuredGroupedAlignedFamily.checkedFamilyAtOriginal_paid data A w
    widthEnough periodFit fits weightsFit).trans
      (MeasuredGroupedAlignedFamily.checkedBudget_mono le_rfl groups le_rfl)
  change factor.2 ≤ _ at classify
  change paid.2 ≤ _ at scan
  change table.2 ≤ _ at distances
  change checked.2 ≤ _ at guarded
  change (match checked.1 with
    | none => ((none : Option (List (Finset (Edge n)))),work+1)
    | some rows => (some (liftRows paid.1.1 rows).1,work+(liftRows paid.1.1 rows).2+1)).2 ≤ _
  unfold budget
  cases result : checked.1 with
  | none =>
    change factor.2+paid.2+table.2+checked.2+1 ≤ _
    omega
  | some rows =>
    have valueEq := MeasuredGroupedAlignedFamily.checkedFamilyAtOriginal_value data A w originalPeriod rfl
    have chosen : DistancePotentialCover.Grouped.checkedAlignedAtOriginal paid.1.2 A w = some rows := by
      exact valueEq.symm.trans result
    have length := (DistancePotentialCover.Grouped.checkedAlignedAtOriginal_sound _ _ _ chosen).1
    change factor.2+paid.2+table.2+checked.2+(liftRows paid.1.1 rows).2+1 ≤ _
    rw [(liftRows_spec paid.1.1 rows).2, length]
    omega

theorem budget_mono {n m width : Nat} (vertices : n ≤ m) :
    budget n width ≤ budget m width := by
  have maskFee := MeasuredHeavyMask.budgetAt_mono vertices (le_refl width)
    (Nat.add_le_add_right vertices 3)
  have distanceFee := MeasuredDistanceCoordinates.buildBudget_mono vertices (le_refl width) (le_refl width)
  have checkedFee := MeasuredGroupedAlignedFamily.checkedBudget_mono vertices vertices (le_refl width)
  unfold budget MeasuredCertifiedPaidFactor.budget BinaryFractionalRows.sumBound
    RationalFactorTunedResidual.paidMaskWorkBudget joinBudget
  gcongr

private def ready {n : Nat} (A : Adjacency n) (w : Weights n) :
    Option (List (Finset (Edge n))) × Nat :=
  let period := MeasuredPotentialPeriod.evaluate w
  let H := BinaryNaturalView.decode period.1
  let positive := (MeasuredPotentialPeriod.evaluate_value w).symm ▸ RationalComputedPotential.period_positive w
  let chosen := run A w period.1 H.1 (BinaryNaturalView.decode_value period.1) positive
  (chosen.1,period.2+H.2+chosen.2)

def build (source : Bits) : Option (Σ n, Option (List (Finset (Edge n)))) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2)
  | some ⟨n,A,w⟩ =>
    let chosen := ready A w
    (some ⟨n,chosen.1⟩,parsed.2+chosen.2)

theorem build_value (source : Bits) :
    (build source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      ⟨n,PaidResidualAlignedFamily.build A w⟩ := by
  simp only [build, MeasuredRescaleWire.unpackPaid_value]
  cases decoded : MeasuredRescaleWire.unpack source with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    have same : (ready A w).1 = PaidResidualAlignedFamily.build A w := by
      unfold ready
      exact run_value A w _ _ _ _ (MeasuredPotentialPeriod.evaluate_value w)
        (MeasuredRescaleWire.unpack_fields decoded).2
    simp only [Option.map_some, same]

def sourceBudget (length : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget length length +
    (length^2+1)*(512*(length^3+2)^2+4) + 16*(length^3+2)^2 +
    budget length (length^3+length+4)

theorem build_paid (source : Bits) : (build source).2 ≤ sourceBudget source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  rw [MeasuredRescaleWire.unpackPaid_value] at parser
  simp only [build, MeasuredRescaleWire.unpackPaid_value]
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [decoded, Option.map_none, Option.getD_none] at parser
    have work := parser.trans (MeasuredDistanceCoordinates.unpackBudget_mono (Nat.zero_le source.length))
    unfold sourceBudget
    exact work.trans (by omega)
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    have dim := (MeasuredRescaleWire.unpack_fields decoded).1
    simp only [decoded, Option.map_some, Option.getD_some] at parser
    have entry := parser.trans (MeasuredDistanceCoordinates.unpackBudget_mono dim)
    let period := MeasuredPotentialPeriod.evaluate w
    let H := BinaryNaturalView.decode period.1
    let positive := (MeasuredPotentialPeriod.evaluate_value w).symm ▸ RationalComputedPotential.period_positive w
    let width := source.length^3+source.length+4
    have periodFit := MeasuredPotentialPeriod.evaluate_width decoded
    have periodCost := MeasuredPotentialPeriod.evaluate_paid decoded
    have periodAdd : period.1.length+1 ≤ source.length^3+2 := by
      change period.1.length ≤ _ at periodFit
      omega
    have decodeCost := (BinaryNaturalView.decode_paid period.1).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left periodAdd 2))
    have fits : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width := fun u v =>
      BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 u v)
        (by unfold width; omega)
    have runner := (run_paid A w period.1 H.1 (BinaryNaturalView.decode_value period.1) positive
      (MeasuredPotentialPeriod.evaluate_value w) (by unfold width; omega)
      (periodFit.trans (by unfold width; omega)) fits).trans (budget_mono dim)
    change (MeasuredRescaleWire.unpackPaid source).2 +
      (period.2+H.2+(run A w period.1 H.1 (BinaryNaturalView.decode_value period.1) positive).2) ≤ _
    change period.2 ≤ _ at periodCost
    change H.2 ≤ _ at decodeCost
    change _ ≤ budget source.length (source.length^3+source.length+4) at runner
    unfold sourceBudget
    omega

end DirectedFlowCutGap.MeasuredPaidResidualAlignedFamily
