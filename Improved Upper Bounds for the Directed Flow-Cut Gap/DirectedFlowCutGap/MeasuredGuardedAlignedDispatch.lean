import DirectedFlowCutGap.GuardedAlignedEdgeFamily
import DirectedFlowCutGap.MeasuredCompatibleAlignedFamily
import DirectedFlowCutGap.MeasuredPaidResidualAlignedFamily

/-! Share original graph preparation across the three short-family guards. -/
namespace DirectedFlowCutGap.MeasuredGuardedAlignedDispatch

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

def select {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n) :
    Option (List (Finset (Edge n))) × Nat :=
  let grouped := MeasuredGroupedAlignedFamily.checkedFamily data w
  match grouped.1 with
  | some cuts => (some cuts,grouped.2+1)
  | none =>
    let compatible := MeasuredCompatibleAlignedFamily.checked data w
    match compatible.1 with
    | some cuts => (some cuts,grouped.2+compatible.2+2)
    | none =>
      let residual := MeasuredPaidResidualAlignedFamily.run data.adjacency w
        data.periodBits data.periodNat data.period_eq data.period_positive
      (residual.1,grouped.2+compatible.2+residual.2+3)

theorem select_value {n width : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (period : value data.periodBits = RationalComputedPotential.period w)
    (entries : data.entries = (MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1)
    (fits : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (select data w).1 = GuardedAlignedEdgeFamily.short data.adjacency w := by
  have grouped := MeasuredGroupedAlignedFamily.checkedFamily_value data w period entries
  have compatible := MeasuredCompatibleAlignedFamily.checked_value data w period entries
  have residual := MeasuredPaidResidualAlignedFamily.run_value data.adjacency w
    data.periodBits data.periodNat data.period_eq data.period_positive period fits
  simp only [select, grouped, compatible, GuardedAlignedEdgeFamily.short]
  split
  · rename_i _ accepted
    simp only [accepted]
  · rename_i refused
    split
    · rename_i _ accepted
      simp only [refused,accepted]
    · rename_i incompatible
      simpa only [refused,incompatible] using residual

def selectBudget (n width : Nat) : Nat :=
  MeasuredGroupedAlignedFamily.checkedBudget n n width +
    MeasuredCompatibleAlignedFamily.checkedBudget n width +
    MeasuredPaidResidualAlignedFamily.budget n width + 3

private theorem selectBudget_mono {n m width : Nat} (vertices : n ≤ m) :
    selectBudget n width ≤ selectBudget m width := by
  have grouped := MeasuredGroupedAlignedFamily.checkedBudget_mono vertices vertices (le_refl width)
  have compatible := MeasuredCompatibleAlignedFamily.checkedBudget_mono vertices (le_refl width)
  have residual := MeasuredPaidResidualAlignedFamily.budget_mono (width := width) vertices
  unfold selectBudget
  gcongr

theorem select_paid {n width : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (period : value data.periodBits = RationalComputedPotential.period w)
    (widthEnough : 4 ≤ width) (periodFit : data.periodBits.length ≤ width)
    (coordsFit : ∀ u v, ((data.entries.get u).get v).2.size ≤ width)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (select data w).2 ≤ selectBudget n width := by
  have groups := MeasuredThresholdSignatures.groupCount_le (fun s t => ((data.entries.get s).get t).1)
  have grouped := (MeasuredGroupedAlignedFamily.checkedFamily_paid data w
    widthEnough periodFit coordsFit weightsFit).trans
      (MeasuredGroupedAlignedFamily.checkedBudget_mono le_rfl groups le_rfl)
  have compatible := MeasuredCompatibleAlignedFamily.checked_paid data w widthEnough periodFit coordsFit weightsFit
  have residual := MeasuredPaidResidualAlignedFamily.run_paid data.adjacency w
    data.periodBits data.periodNat data.period_eq data.period_positive period widthEnough periodFit weightsFit
  unfold select selectBudget
  dsimp only
  split
  · omega
  · split <;> omega

def build (source : Bits) : Option (Σ n, Option (List (Finset (Edge n)))) × Nat :=
  let prepared := MeasuredDistanceCoordinates.prepareRetainedWithWeights source
  match prepared.1 with
  | none => (none,prepared.2)
  | some ⟨n,w,data⟩ =>
    let checked := select data w
    (some ⟨n,checked.1⟩,prepared.2+checked.2)

private theorem retained {source : Bits} {n : Nat} {w : Weights n}
    {data : MeasuredDistanceCoordinates.Retained n}
    (reached : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩) :
    (MeasuredDistanceCoordinates.prepareRetained source).1 = some ⟨n,data⟩ := by
  simpa only [reached,Option.map_some] using
    (congrArg Prod.fst (MeasuredDistanceCoordinates.prepareRetainedWithWeights_refines source)).symm

theorem build_value (source : Bits) :
    (build source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      ⟨n,GuardedAlignedEdgeFamily.short A w⟩ := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    have absent := MeasuredDistanceCoordinates.prepareRetainedWithWeights_value source
    simp only [decoded,Option.map_none] at absent
    simp only [build,absent,Option.map_none]
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    have existsData : ∃ data : MeasuredDistanceCoordinates.Retained n,
        (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩ := by
      rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_some]
      exact ⟨_,rfl⟩
    obtain ⟨data,reached⟩ := existsData
    obtain ⟨adjacency,period,entries⟩ := MeasuredDistanceCoordinates.prepareRetained_cells (retained reached) decoded
    have exact := select_value data w period (by simpa only [adjacency] using entries)
      (MeasuredRescaleWire.unpack_fields decoded).2
    simp only [build,reached,Option.map_some,exact,adjacency]

def sourceBudget (length : Nat) : Nat :=
  MeasuredDistanceCoordinates.prepareBudget length + selectBudget length (length^3+length+4)

theorem build_paid (source : Bits) : (build source).2 ≤ sourceBudget source.length := by
  have prepared : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).2 ≤
      MeasuredDistanceCoordinates.prepareBudget source.length := by
    rw [show (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).2 =
      (MeasuredDistanceCoordinates.prepareRetained source).2 from
        congrArg Prod.snd (MeasuredDistanceCoordinates.prepareRetainedWithWeights_refines source)]
    exact MeasuredDistanceCoordinates.prepareRetained_paid source
  cases reached : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 with
  | none =>
    simp only [build,reached,sourceBudget]
    exact prepared.trans (Nat.le_add_right _ _)
  | some tagged =>
    obtain ⟨n,w,data⟩ := tagged
    have literal : ∃ A : Adjacency n, MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩ := by
      rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value] at reached
      obtain ⟨original,decoded,matching⟩ := Option.map_eq_some_iff.mp reached
      obtain ⟨m,A,v⟩ := original
      cases matching
      exact ⟨A,decoded⟩
    obtain ⟨A,decoded⟩ := literal
    obtain ⟨_,period,_⟩ := MeasuredDistanceCoordinates.prepareRetained_cells (retained reached) decoded
    obtain ⟨dim,periodFit,coordsFit⟩ := MeasuredDistanceCoordinates.prepareRetained_bounds (retained reached)
    let width := source.length^3+source.length+4
    have fits : source.length^3+1 ≤ width := by unfold width; omega
    have weightWidths (u v : Fin n) : StoredBounded ((w.get u).get v) width :=
      BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 u v)
        (by unfold width; omega)
    have charged := (select_paid data w period (by unfold width; omega) (periodFit.trans fits)
      (fun u v => (coordsFit u v).trans fits) weightWidths).trans (selectBudget_mono dim)
    simp only [build,reached,sourceBudget]
    exact Nat.add_le_add prepared charged

end DirectedFlowCutGap.MeasuredGuardedAlignedDispatch
