import DirectedFlowCutGap.DistancePotentialCover
import DirectedFlowCutGap.MeasuredCompatibleSources
import DirectedFlowCutGap.MeasuredCertifiedPaidFactor
import DirectedFlowCutGap.MeasuredGuardedAlignedBands

/-! Use charged compatible grouping and cut assembly on a retained distance table. -/
namespace DirectedFlowCutGap.MeasuredCompatibleAlignedFamily

open scoped BigOperators
open BinaryArithmetic (Bits value value_lt)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

private def flags {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (s v : Fin n) : Bool :=
  ((data.entries.get s).get v).1

private def coords {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (s v : Fin n) : Nat :=
  ((data.entries.get s).get v).2

private def minima {n : Nat} (H : Nat) (coords : Fin n → Fin n → Nat)
    (gs : List (List (Fin n))) : Vector (Vector (Nat × Nat) n) gs.length :=
  let groupArray : Vector (List (Fin n)) gs.length := ⟨gs.toArray, by simp⟩
  Vector.ofFn fun j => Vector.ofFn fun v =>
    MeasuredClippedMin.run H (fun s => coords s v) (groupArray.get j)

private theorem minima_cell {n : Nat} (H : Nat) (coords : Fin n → Fin n → Nat)
    (gs : List (List (Fin n))) (j : Fin gs.length) (v : Fin n) :
    ((minima H coords gs).get j).get v = MeasuredClippedMin.run H (fun s => coords s v) (gs.get j) := by
  simp [minima, Vector.get_eq_getElem, List.get_eq_getElem]

private def assemble {n : Nat} (H : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) :
    Vector (Vector (Nat × Nat) n) (MeasuredCompatibleSources.group H flag coords).1.length × Nat :=
  let formed := MeasuredCompatibleSources.group H flag coords
  let positions := minima H coords formed.1
  (positions, formed.2 + (∑ j : Fin formed.1.length, ∑ v : Fin n, ((positions.get j).get v).2) +
    formed.1.length*(n+2)+2)

private theorem within {n : Nat} (H : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) (j : Fin (MeasuredCompatibleSources.group H flag coords).1.length)
    (v : Fin n) :
    ((((assemble H flag coords).1.get j).get v).1) ≤ H := by
  simp only [assemble, minima_cell]
  exact MeasuredClippedMin.within _ _ _

private theorem assemble_value {n : Nat} {Result : Type} (H : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) (consume : ∀ {k : Nat}, (Fin k → Fin n → Nat) → Result) :
    consume (fun j v => (((assemble H flag coords).1.get j).get v).1) =
      let verts := List.finRange n
      let gs := MeasuredCompatiblePlacement.reference (fun s r =>
        ((verts.filter (flag s)).all fun t => decide (H ≤ coords r t)) &&
        ((verts.filter (flag r)).all fun t => decide (H ≤ coords s t)))
        (verts.filter fun s => verts.any (flag s))
      consume (fun (j : Fin gs.length) (v : Fin n) =>
        (gs.get j).foldr (fun s tail => min (coords s v) tail) H) := by
  simp only [assemble, minima_cell, MeasuredClippedMin.run_value]
  exact congrArg (fun gs : List (List (Fin n)) => consume
    (fun (j : Fin gs.length) v => (gs.get j).foldr (fun s tail => min (coords s v) tail) H))
    (MeasuredCompatibleSources.group_value H flag coords)

private def assembleBudget (n width : Nat) : Nat :=
  MeasuredCompatibleSources.groupBudget n width +
    (2*n)*n*MeasuredClippedMin.budget width (2*n) + (2*n)*(n+2)+2

private theorem assemble_paid {n width : Nat} (H : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) (periodFit : H.size ≤ width)
    (coordFit : ∀ s v, (coords s v).size ≤ width) :
    (assemble H flag coords).2 ≤ assembleBudget n width := by
  let formed := MeasuredCompatibleSources.group H flag coords
  let positions := minima H coords formed.1
  have grouping := MeasuredCompatibleSources.group_paid H flag coords periodFit coordFit
  have shape := MeasuredCompatibleSources.group_shape H flag coords
  have work (j : Fin formed.1.length) (v : Fin n) :
      ((positions.get j).get v).2 ≤ MeasuredClippedMin.budget width (2*n) := by
    simp only [positions, minima_cell]
    exact (MeasuredClippedMin.run_paid H (fun s => coords s v) (formed.1.get j)
      periodFit (fun s _ => coordFit s v)).trans
        (MeasuredClippedMin.budget_mono le_rfl (shape.2 _ (List.get_mem _ _)))
  have sums : (∑ j : Fin formed.1.length, ∑ v : Fin n, ((positions.get j).get v).2) ≤
      (2*n)*n*MeasuredClippedMin.budget width (2*n) := by
    calc
      _ ≤ ∑ _ : Fin formed.1.length, ∑ _ : Fin n, MeasuredClippedMin.budget width (2*n) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum fun v _ => work j v)
      _ = formed.1.length*n*MeasuredClippedMin.budget width (2*n) := by simp [mul_assoc]
      _ ≤ _ := by gcongr; exact shape.1
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add grouping sums) (Nat.mul_le_mul_right _ shape.1)) _

private def checkedAtPeriod {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (H : Nat) (periodEq : H = value data.periodBits) (w : Weights n) :
    Option (List (Finset (Edge n))) × Nat :=
  let factor := MeasuredCertifiedPaidFactor.prepare data.adjacency w
  let positions := assemble H (flags data) (coords data)
  let checked := MeasuredGuardedAlignedBands.runAtPeriod data.adjacency
    (fun j v => ((positions.1.get j).get v).1) data.periodBits H periodEq data.period_positive
    (fun j v => (within H (flags data) (coords data) j v).trans periodEq.le) factor.1.1 w
  (checked.1, factor.2+positions.2+checked.2+2)

def checked {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n) :
    Option (List (Finset (Edge n))) × Nat :=
  checkedAtPeriod data data.periodNat data.period_eq w

private theorem checked_normalized {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n) :
    checked data w = checkedAtPeriod data (value data.periodBits) rfl w := by
  have refines (H : Nat) (periodEq : H = value data.periodBits) :
      checkedAtPeriod data H periodEq w = checkedAtPeriod data (value data.periodBits) rfl w := by
    subst H
    rfl
  exact refines _ _

theorem checked_value {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (periodEq : value data.periodBits = RationalComputedPotential.period w)
    (entries : data.entries = (MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1) :
    (checked data w).1 =
      DistancePotentialCover.Compatible.checkedAlignedAtOriginal data.adjacency data.adjacency w := by
  let quota : Edge n → Nat := fun e =>
    4 * RationalCheckedCorridorFamily.lowerFactor n
      (RationalEdgeDecomposition.originalTotal data.adjacency w) * RationalComputedPotential.scaled w e
  let consume : ∀ {k : Nat}, (Fin k → Fin n → Nat) → Option (List (Finset (Edge n))) :=
    fun P => AlignedPotentialBandFamily.checkedFamily data.adjacency P data.period_positive quota
  have refines : (checked data w).1 =
      consume (fun j v => ((((assemble (value data.periodBits) (flags data) (coords data)).1.get j).get v).1)) := by
    rw [checked_normalized]
    simp only [checkedAtPeriod, MeasuredGuardedAlignedBands.runAtPeriod_eq,
      MeasuredGuardedAlignedBands.run_value _ _ _ _ _ _ _ periodEq,
      MeasuredCertifiedPaidFactor.prepare_value, consume, quota]
  have flagEq : flags data = fun s t =>
      (((MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1.get s).get t).1 := by
    funext s t
    simp only [flags, entries]
  have coordEq : coords data = fun s t =>
      (((MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1.get s).get t).2 := by
    funext s t
    simp only [coords, entries]
  rw [refines, assemble_value _ _ _ consume, flagEq, coordEq]
  exact DistancePotentialCover.Compatible.checkedAlignedAtOriginal_fromEntries
    data.adjacency data.adjacency w data.periodBits periodEq data.period_positive

def checkedBudget (n width : Nat) : Nat :=
  MeasuredCertifiedPaidFactor.budget n width + assembleBudget n width +
    MeasuredGuardedAlignedBands.budget n (2*n) width + 2

set_option maxHeartbeats 600000 in
theorem checked_paid {n width : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (widthEnough : 4 ≤ width) (periodFit : data.periodBits.length ≤ width)
    (coordsFit : ∀ s v, (coords data s v).size ≤ width)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (checked data w).2 ≤ checkedBudget n width := by
  let A := data.adjacency
  let factor := MeasuredCertifiedPaidFactor.prepare A w
  let positions := assemble (value data.periodBits) (flags data) (coords data)
  have factorFee := MeasuredCertifiedPaidFactor.prepare_paid A w (by omega : 1 ≤ width) weightsFit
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
  have construction := assemble_paid (value data.periodBits) (flags data) (coords data) periodSize coordsFit
  have checkedFee := MeasuredGuardedAlignedBands.run_paid A (fun j v => ((positions.1.get j).get v).1)
    data.periodBits data.period_positive (within (value data.periodBits) (flags data) (coords data))
    factor.1.1 w periodFit factorFit weightsFit
  have count := (MeasuredCompatibleSources.group_shape (value data.periodBits) (flags data) (coords data)).1
  have envelope := MeasuredGuardedAlignedBands.budget_mono (le_refl n) count (le_refl width)
  rw [checked_normalized]
  simp only [checkedAtPeriod, MeasuredGuardedAlignedBands.runAtPeriod_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add factorFee construction)
    (checkedFee.trans envelope)) 2

private theorem checkedBudget_mono {n m width limit : Nat} (vertices : n ≤ m) (fits : width ≤ limit) :
    checkedBudget n width ≤ checkedBudget m limit := by
  have groupFee := MeasuredCompatibleSources.groupBudget_mono vertices fits
  have groupCount := Nat.mul_le_mul_left 2 vertices
  have minimumFee := MeasuredClippedMin.budget_mono fits groupCount
  have checkFee := MeasuredGuardedAlignedBands.budget_mono vertices groupCount fits
  unfold checkedBudget assembleBudget MeasuredCertifiedPaidFactor.budget BinaryFractionalRows.sumBound
  gcongr

/-- Decode once, and retain the recorded fee through rejection or accepted cut assembly. -/
def build (source : Bits) : Option (Σ n, Option (List (Finset (Edge n)))) × Nat :=
  let parsed := MeasuredDistanceCoordinates.prepareRetainedWithWeights source
  match parsed.1 with
  | none => (none,parsed.2)
  | some ⟨n,w,data⟩ =>
    let result := checked data w
    (some ⟨n,result.1⟩,parsed.2+result.2)

private theorem reached_coords {source : Bits} {n : Nat} {w : Weights n}
    {data : MeasuredDistanceCoordinates.Retained n}
    (reached : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩) :
    (MeasuredDistanceCoordinates.prepareRetained source).1 = some ⟨n,data⟩ := by
  simpa only [reached, Option.map_some] using
    (congrArg Prod.fst (MeasuredDistanceCoordinates.prepareRetainedWithWeights_refines source)).symm

theorem build_value (source : Bits) :
    (build source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      ⟨n,DistancePotentialCover.Compatible.checkedAlignedAtOriginal A A w⟩ := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    have absent := MeasuredDistanceCoordinates.prepareRetainedWithWeights_value source
    simp only [decoded, Option.map_none] at absent
    simp only [build, absent, Option.map_none]
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    have existsData : ∃ data : MeasuredDistanceCoordinates.Retained n,
        (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩ := by
      rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value, decoded, Option.map_some]
      exact ⟨_,rfl⟩
    obtain ⟨data,reached⟩ := existsData
    obtain ⟨adjacency,periodEq,entries⟩ :=
      MeasuredDistanceCoordinates.prepareRetained_cells (reached_coords reached) decoded
    have matching := checked_value data w periodEq (by simpa only [adjacency] using entries)
    simp only [build, reached, Option.map_some, matching, adjacency]

def sourceBudget (length : Nat) : Nat :=
  MeasuredDistanceCoordinates.prepareBudget length + checkedBudget length (length^3+length+4)

theorem build_paid (source : Bits) : (build source).2 ≤ sourceBudget source.length := by
  have prepareFee : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).2 ≤
      MeasuredDistanceCoordinates.prepareBudget source.length := by
    rw [show (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).2 =
      (MeasuredDistanceCoordinates.prepareRetained source).2 from
        congrArg Prod.snd (MeasuredDistanceCoordinates.prepareRetainedWithWeights_refines source)]
    exact MeasuredDistanceCoordinates.prepareRetained_paid source
  cases reached : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 with
  | none =>
    simp only [build, reached, sourceBudget]
    exact prepareFee.trans (Nat.le_add_right _ _)
  | some parsed =>
    obtain ⟨n,w,data⟩ := parsed
    have literal : ∃ A : Adjacency n, MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩ := by
      rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value] at reached
      obtain ⟨original,decoded,matching⟩ := Option.map_eq_some_iff.mp reached
      obtain ⟨m,A,v⟩ := original
      cases matching
      exact ⟨A,decoded⟩
    obtain ⟨_,decoded⟩ := literal
    obtain ⟨dim,periodFit,coordsFit⟩ :=
      MeasuredDistanceCoordinates.prepareRetained_bounds (reached_coords reached)
    let width := source.length^3+source.length+4
    have fits : source.length^3+1 ≤ width := by unfold width; omega
    have weightWidths (u v : Fin n) : StoredBounded ((w.get u).get v) width :=
      BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 u v)
        (by unfold width; omega)
    have checkFee := checked_paid data w (by unfold width; omega) (periodFit.trans fits)
      (fun u v => (coordsFit u v).trans fits) weightWidths
    simp only [build, reached, sourceBudget]
    exact Nat.add_le_add prepareFee (checkFee.trans (checkedBudget_mono dim (le_refl width)))

end DirectedFlowCutGap.MeasuredCompatibleAlignedFamily
