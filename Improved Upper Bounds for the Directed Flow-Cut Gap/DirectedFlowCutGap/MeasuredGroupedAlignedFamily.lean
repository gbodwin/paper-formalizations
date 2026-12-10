import DirectedFlowCutGap.DistancePotentialCover
import DirectedFlowCutGap.MeasuredAlignedPotentialBands
import DirectedFlowCutGap.MeasuredCertifiedPaidFactor
import DirectedFlowCutGap.MeasuredDistanceCoordinates
import DirectedFlowCutGap.MeasuredGroupedBandFamily
import DirectedFlowCutGap.MeasuredGuardedAlignedBands

/-! Construct aligned cuts from the measured original distance table. -/
namespace DirectedFlowCutGap.MeasuredGroupedAlignedFamily

open BinaryArithmetic (Bits value value_lt)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open MeasuredDistanceCoordinates (prepareRetained)
open MeasuredThresholdSignatures (prepare)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

private def flags {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (s v : Fin n) : Bool :=
  ((data.entries.get s).get v).1

private def coordinates {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (s v : Fin n) : Nat :=
  ((data.entries.get s).get v).2

def family {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) : List (Finset (Edge n)) × Nat :=
  let groups := MeasuredGroupedBandFamily.prepareCoordinates (value data.periodBits) (flags data) (coordinates data)
  let cuts := MeasuredAlignedPotentialBands.family data.adjacency
    (fun j v => ((groups.1.get j).get v).1) data.periodBits data.period_positive
    (MeasuredGroupedBandFamily.prepareCoordinates_clipped (value data.periodBits) (flags data) (coordinates data))
  (cuts.1, groups.2+cuts.2+2)

private def applyCoordinates {n : Nat} {Result : Type} (H : Nat)
    (flag : Fin n → Fin n → Bool) (coords : Fin n → Fin n → Nat)
    (consume : ∀ {k : Nat}, (Fin k → Fin n → Nat) → Result) : Result :=
  let vertices := List.finRange n
  let signature := fun s => vertices.filter (flag s)
  let keys := ((vertices.filter fun s => vertices.any (flag s)).map signature).eraseDups
  let positions := fun (j : Fin keys.length) (v : Fin n) =>
    (vertices.filter fun s => signature s == keys.get j).foldr (fun s tail => min (coords s v) tail) H
  consume positions

private theorem applyCoordinates_value {n : Nat} {Result : Type}
    (data : MeasuredDistanceCoordinates.Retained n)
    (consume : ∀ {k : Nat}, (Fin k → Fin n → Nat) → Result) :
    consume (fun j v => ((((MeasuredGroupedBandFamily.prepareCoordinates (value data.periodBits)
      (flags data) (coordinates data)).1.get j).get v).1)) =
    applyCoordinates (value data.periodBits) (flags data) (coordinates data) consume := by
  simp only [MeasuredGroupedBandFamily.prepareCoordinates_value]
  exact congrArg (fun keys : List (List (Fin n)) => consume
    (fun (j : Fin keys.length) v =>
      ((List.finRange n).filter fun s => (List.finRange n).filter (flags data s) == keys.get j).foldr
        (fun s tail => min (coordinates data s v) tail) (value data.periodBits)))
    (MeasuredThresholdSignatures.prepare_groups (flags data))

private def fromCoordinates {n : Nat} (A : Adjacency n) (H : Nat) (positive : 0 < H)
    (flag : Fin n → Fin n → Bool) (coords : Fin n → Fin n → Nat) : List (Finset (Edge n)) :=
  applyCoordinates H flag coords (fun P => AlignedPotentialBandFamily.family A P positive)

theorem family_value {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) :
    (family data).1 = fromCoordinates data.adjacency (value data.periodBits) data.period_positive
      (flags data) (coordinates data) := by
  simp only [family, MeasuredAlignedPotentialBands.family_value, fromCoordinates]
  exact applyCoordinates_value data (fun P => AlignedPotentialBandFamily.family data.adjacency P data.period_positive)

theorem family_length {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) : (family data).1.length = n+1 := by
  rw [family_value, fromCoordinates, applyCoordinates]
  exact AlignedPotentialBandFamily.family_length ..

def familyBudget (n k width : Nat) : Nat :=
  MeasuredGroupedBandFamily.coordinateBudget n k width + MeasuredAlignedPotentialBands.budget n k width + 2

theorem family_paid {n width : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (periodFit : data.periodBits.length ≤ width) (coordinateFit : ∀ s v, (coordinates data s v).size ≤ width) :
    (family data).2 ≤ familyBudget n (prepare (flags data)).1.2.length width := by
  have periodSize := (Nat.size_le.mpr (value_lt data.periodBits)).trans periodFit
  have grouped := MeasuredGroupedBandFamily.prepareCoordinates_paid (value data.periodBits)
    (flags data) (coordinates data) periodSize coordinateFit
  have emitted := MeasuredAlignedPotentialBands.family_paid data.adjacency
    (fun j v => (((MeasuredGroupedBandFamily.prepareCoordinates (value data.periodBits)
      (flags data) (coordinates data)).1.get j).get v).1) data.periodBits data.period_positive
    (MeasuredGroupedBandFamily.prepareCoordinates_clipped (value data.periodBits) (flags data) (coordinates data))
    periodFit
  exact Nat.add_le_add_right (Nat.add_le_add grouped emitted) 2

/-- The fee includes construction after parsing; the structural acceptance test is separate. -/
def build (source : Bits) : Option (Σ n, List (Finset (Edge n))) × Nat :=
  let prepared := prepareRetained source
  match prepared.1 with
  | none => (none,prepared.2)
  | some ⟨n,data⟩ =>
    let cuts := family data
    (some ⟨n,cuts.1⟩,prepared.2+cuts.2)

theorem build_length {source : Bits} {n : Nat} {cuts : List (Finset (Edge n))}
    (built : (build source).1 = some ⟨n,cuts⟩) : cuts.length = n+1 := by
  cases reached : (prepareRetained source).1 with
  | none => simp only [build,reached,reduceCtorEq] at built
  | some ready =>
    obtain ⟨m,data⟩ := ready
    simp only [build,reached,Option.some.injEq] at built
    obtain ⟨rfl,equal⟩ := Sigma.mk.inj built
    obtain rfl := eq_of_heq equal
    exact family_length data

def sourceBudget (length : Nat) : Nat :=
  MeasuredDistanceCoordinates.prepareBudget length + familyBudget length length (length^3+1)

theorem build_paid (source : Bits) : (build source).2 ≤ sourceBudget source.length := by
  have parse := MeasuredDistanceCoordinates.prepareRetained_paid source
  cases reached : (prepareRetained source).1 with
  | none =>
    simp only [build,reached,sourceBudget]
    exact parse.trans (Nat.le_add_right _ _)
  | some parsed =>
    obtain ⟨n,data⟩ := parsed
    obtain ⟨dim,periodFit,coordinateFit⟩ := MeasuredDistanceCoordinates.prepareRetained_bounds reached
    let k := (prepare (flags data)).1.2.length
    have groups : k ≤ source.length := (MeasuredThresholdSignatures.groupCount_le (flags data)).trans dim
    have grouped := MeasuredGroupedBandFamily.coordinateBudget_mono dim groups
      (le_refl (source.length^3+1))
    have emitted := MeasuredAlignedPotentialBands.budget_mono dim groups (le_refl (source.length^3+1))
    have construct := family_paid data periodFit coordinateFit
    simp only [build,reached,sourceBudget]
    exact Nat.add_le_add parse (construct.trans (Nat.add_le_add_right (Nat.add_le_add grouped emitted) 2))

theorem build_eq_of_guard {source : Bits} {n : Nat} {data : MeasuredDistanceCoordinates.Retained n}
    {A : BinaryFractionalWalkOracle.Adjacency n} {w : RationalEdgeThresholds.Weights n}
    {cuts : List (Finset (Edge n))}
    (reached : (prepareRetained source).1 = some ⟨n,data⟩)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (chosen : DistancePotentialCover.Grouped.edgeCheckedAlignedFamily A w = some cuts) :
    (build source).1 = some ⟨n,cuts⟩ := by
  obtain ⟨adjacency,periodEq,entries⟩ := MeasuredDistanceCoordinates.prepareRetained_cells reached decoded
  have same := DistancePotentialCover.Grouped.alignedFamily_fromEntries A w data.periodBits
    periodEq data.period_positive chosen
  have flagEq : flags data = (fun s t => (((MeasuredDistanceCoordinates.build A w data.periodBits).1.get s).get t).1) := by
    funext s t
    simp only [flags,entries]
  have coordinateEq : coordinates data =
      (fun s t => (((MeasuredDistanceCoordinates.build A w data.periodBits).1.get s).get t).2) := by
    funext s t
    simp only [coordinates,entries]
  simp only [build,reached,Option.some.injEq]
  congr 1
  rw [family_value, flagEq, coordinateEq, adjacency]
  exact same

private def checkedFamilyAtPeriod {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (original : Adjacency n) (periodValue : Nat) (periodEq : periodValue = value data.periodBits) (w : Weights n) :
    Option (List (Finset (Edge n))) × Nat :=
  let factor := MeasuredCertifiedPaidFactor.prepare original w
  let groups := MeasuredGroupedBandFamily.prepareCoordinates periodValue (flags data) (coordinates data)
  let run := MeasuredGuardedAlignedBands.runAtPeriod data.adjacency
    (fun j v => ((groups.1.get j).get v).1) data.periodBits periodValue periodEq data.period_positive
    (fun j v => (MeasuredGroupedBandFamily.prepareCoordinates_clipped periodValue
      (flags data) (coordinates data) j v).trans periodEq.le)
    factor.1.1 w
  (run.1,factor.2+groups.2+run.2+2)

/-- Use the original budget while forming cuts on the retained graph. -/
def checkedFamilyAtOriginal {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (original : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × Nat :=
  checkedFamilyAtPeriod data original data.periodNat data.period_eq w

/-- Check the prepared coordinates against the original quota before emitting cuts.
The grouping and schedule reuse the natural period already decoded by the parser. -/
def checkedFamily {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n) :
    Option (List (Finset (Edge n))) × Nat :=
  checkedFamilyAtOriginal data data.adjacency w

private theorem checkedFamilyAtPeriod_eq {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (original : Adjacency n) (periodValue : Nat) (periodEq : periodValue = value data.periodBits) (w : Weights n) :
    checkedFamilyAtPeriod data original periodValue periodEq w =
      checkedFamilyAtPeriod data original (value data.periodBits) rfl w := by
  subst periodValue
  rfl

private theorem checkedFamily_normalized {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (original : Adjacency n) (w : Weights n) :
    checkedFamilyAtOriginal data original w = checkedFamilyAtPeriod data original (value data.periodBits) rfl w :=
  checkedFamilyAtPeriod_eq data original data.periodNat data.period_eq w

theorem checkedFamilyAtOriginal_value {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (original : Adjacency n) (w : Weights n)
    (periodEq : value data.periodBits = RationalComputedPotential.period w)
    (entries : data.entries = (MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1) :
    (checkedFamilyAtOriginal data original w).1 =
      DistancePotentialCover.Grouped.checkedAlignedAtOriginal data.adjacency original w := by
  let quota : Edge n → Nat := fun e =>
    4 * RationalCheckedCorridorFamily.lowerFactor n (RationalEdgeDecomposition.originalTotal original w) *
      RationalComputedPotential.scaled w e
  let consume : ∀ {k : Nat}, (Fin k → Fin n → Nat) → Option (List (Finset (Edge n))) :=
    fun P => AlignedPotentialBandFamily.checkedFamily data.adjacency P data.period_positive quota
  have refines : (checkedFamilyAtOriginal data original w).1 =
      consume (fun j v => ((((MeasuredGroupedBandFamily.prepareCoordinates (value data.periodBits)
        (flags data) (coordinates data)).1.get j).get v).1)) := by
    rw [checkedFamily_normalized]
    simp only [checkedFamilyAtPeriod,
      MeasuredGuardedAlignedBands.runAtPeriod_eq, MeasuredGuardedAlignedBands.run_value _ _ _ _ _ _ _ periodEq,
      MeasuredCertifiedPaidFactor.prepare_value, consume, quota]
  have flagEq : flags data = (fun s t =>
      (((MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1.get s).get t).1) := by
    funext s t
    simp only [flags,entries]
  have coordEq : coordinates data = (fun s t =>
      (((MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1.get s).get t).2) := by
    funext s t
    simp only [coordinates,entries]
  rw [refines, applyCoordinates_value data consume, flagEq, coordEq]
  exact DistancePotentialCover.Grouped.checkedAlignedAtOriginal_fromEntries data.adjacency original w
    data.periodBits periodEq data.period_positive

theorem checkedFamily_value {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (periodEq : value data.periodBits = RationalComputedPotential.period w)
    (entries : data.entries = (MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1) :
    (checkedFamily data w).1 = DistancePotentialCover.Grouped.edgeCheckedAlignedFamily data.adjacency w :=
  checkedFamilyAtOriginal_value data data.adjacency w periodEq entries

def checkedBudget (n k width : Nat) : Nat :=
  MeasuredCertifiedPaidFactor.budget n width + MeasuredGroupedBandFamily.coordinateBudget n k width +
    MeasuredGuardedAlignedBands.budget n k width + 2

set_option maxHeartbeats 600000 in
theorem checkedFamilyAtOriginal_paid {n width : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (original : Adjacency n) (w : Weights n)
    (widthEnough : 4 ≤ width) (periodFit : data.periodBits.length ≤ width)
    (coordinatesFit : ∀ s v, (coordinates data s v).size ≤ width)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (checkedFamilyAtOriginal data original w).2 ≤ checkedBudget n (prepare (flags data)).1.2.length width := by
  let A := data.adjacency
  let factor := MeasuredCertifiedPaidFactor.prepare original w
  let grouped := MeasuredGroupedBandFamily.prepareCoordinates (value data.periodBits) (flags data) (coordinates data)
  have factorFee := MeasuredCertifiedPaidFactor.prepare_paid original w (by omega : 1 ≤ width) weightsFit
  have factorSmall : factor.1.1 ≤ 2 := by
    dsimp only [factor]
    rw [MeasuredCertifiedPaidFactor.prepare_value]
    unfold RationalCheckedCorridorFamily.lowerFactor
    split
    · exact le_rfl
    · split <;> omega
  have factorFit : (4*factor.1.1).size ≤ width :=
    (Nat.size_le_size (Nat.mul_le_mul_left 4 factorSmall)).trans
      ((by decide : (4*2 : Nat).size ≤ 4).trans widthEnough)
  have periodSize := (Nat.size_le.mpr (value_lt data.periodBits)).trans periodFit
  have groupedFee := MeasuredGroupedBandFamily.prepareCoordinates_paid (value data.periodBits)
    (flags data) (coordinates data) periodSize coordinatesFit
  have runFee := MeasuredGuardedAlignedBands.run_paid A (fun j v => ((grouped.1.get j).get v).1)
    data.periodBits data.period_positive
    (MeasuredGroupedBandFamily.prepareCoordinates_clipped (value data.periodBits) (flags data) (coordinates data))
    factor.1.1 w periodFit factorFit weightsFit
  rw [checkedFamily_normalized]
  simp only [checkedFamilyAtPeriod, MeasuredGuardedAlignedBands.runAtPeriod_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add factorFee groupedFee) runFee) 2

theorem checkedFamily_paid {n width : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (widthEnough : 4 ≤ width) (periodFit : data.periodBits.length ≤ width)
    (coordinatesFit : ∀ s v, (coordinates data s v).size ≤ width)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (checkedFamily data w).2 ≤ checkedBudget n (prepare (flags data)).1.2.length width :=
  checkedFamilyAtOriginal_paid data data.adjacency w widthEnough periodFit coordinatesFit weightsFit

/-- Malformed frames, structural refusal, and accepted cuts have distinct results. -/
def checkedBuild (source : Bits) : Option (Σ n, Option (List (Finset (Edge n)))) × Nat :=
  let prepared := MeasuredDistanceCoordinates.prepareRetainedWithWeights source
  match prepared.1 with
  | none => (none,prepared.2)
  | some ⟨n,w,data⟩ =>
    let checked := checkedFamily data w
    (some ⟨n,checked.1⟩,prepared.2+checked.2)

private theorem retained_of_weights {source : Bits} {n : Nat} {w : Weights n}
    {data : MeasuredDistanceCoordinates.Retained n}
    (reached : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩) :
    (prepareRetained source).1 = some ⟨n,data⟩ := by
  simpa only [reached, Option.map_some] using
    (congrArg Prod.fst (MeasuredDistanceCoordinates.prepareRetainedWithWeights_refines source)).symm

theorem checkedBuild_value (source : Bits) :
    (checkedBuild source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      ⟨n,DistancePotentialCover.Grouped.edgeCheckedAlignedFamily A w⟩ := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    have reached := MeasuredDistanceCoordinates.prepareRetainedWithWeights_value source
    simp only [decoded, Option.map_none] at reached
    simp only [checkedBuild, reached, Option.map_none]
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    have existsData : ∃ data : MeasuredDistanceCoordinates.Retained n,
        (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩ := by
      rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value, decoded, Option.map_some]
      exact ⟨_,rfl⟩
    obtain ⟨data,reached⟩ := existsData
    obtain ⟨adjacency,periodEq,entries⟩ :=
      MeasuredDistanceCoordinates.prepareRetained_cells (retained_of_weights reached) decoded
    have matching := checkedFamily_value data w periodEq (by simpa only [adjacency] using entries)
    simp only [checkedBuild, reached, Option.map_some, matching, adjacency]

private theorem decoded_of_weights {source : Bits} {n : Nat} {w : Weights n}
    {data : MeasuredDistanceCoordinates.Retained n}
    (reached : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩) :
    ∃ A : Adjacency n, MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩ := by
  rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value] at reached
  obtain ⟨parsed,decoded,matched⟩ := Option.map_eq_some_iff.mp reached
  obtain ⟨m,A,v⟩ := parsed
  cases matched
  exact ⟨A,decoded⟩

theorem checkedBudget_mono {n m k l width limit : Nat}
    (vertices : n ≤ m) (groups : k ≤ l) (fits : width ≤ limit) :
    checkedBudget n k width ≤ checkedBudget m l limit := by
  have groupsFee := MeasuredGroupedBandFamily.coordinateBudget_mono vertices groups fits
  have checkFee := MeasuredGuardedAlignedBands.budget_mono vertices groups fits
  unfold checkedBudget MeasuredCertifiedPaidFactor.budget BinaryFractionalRows.sumBound
  gcongr

def checkedSourceBudget (length : Nat) : Nat :=
  MeasuredDistanceCoordinates.prepareBudget length + checkedBudget length length (length^3+length+4)

theorem checkedBuild_paid (source : Bits) : (checkedBuild source).2 ≤ checkedSourceBudget source.length := by
  have prepareFee : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).2 ≤
      MeasuredDistanceCoordinates.prepareBudget source.length := by
    rw [show (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).2 =
      (prepareRetained source).2 from congrArg Prod.snd (MeasuredDistanceCoordinates.prepareRetainedWithWeights_refines source)]
    exact MeasuredDistanceCoordinates.prepareRetained_paid source
  cases reached : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 with
  | none =>
    simp only [checkedBuild, reached, checkedSourceBudget]
    exact prepareFee.trans (Nat.le_add_right _ _)
  | some parsed =>
    obtain ⟨n,w,data⟩ := parsed
    obtain ⟨_,decoded⟩ := decoded_of_weights reached
    obtain ⟨dim,periodFit,coordinatesFit⟩ :=
      MeasuredDistanceCoordinates.prepareRetained_bounds (retained_of_weights reached)
    let width := source.length^3+source.length+4
    have fits : source.length^3+1 ≤ width := by unfold width; omega
    have weightWidths (u v : Fin n) : StoredBounded ((w.get u).get v) width :=
      BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 u v)
        (by unfold width; omega)
    have runFee := checkedFamily_paid data w (by unfold width; omega) (periodFit.trans fits)
      (fun u v => (coordinatesFit u v).trans fits) weightWidths
    have groups := (MeasuredThresholdSignatures.groupCount_le (flags data)).trans dim
    simp only [checkedBuild,reached,checkedSourceBudget]
    exact Nat.add_le_add prepareFee (runFee.trans (checkedBudget_mono dim groups (le_refl width)))

end DirectedFlowCutGap.MeasuredGroupedAlignedFamily
