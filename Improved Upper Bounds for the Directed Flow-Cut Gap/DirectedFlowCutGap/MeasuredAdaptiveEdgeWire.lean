import DirectedFlowCutGap.RationalAdaptiveEdgeWire
import DirectedFlowCutGap.MeasuredAdaptiveBudgetArithmetic
import DirectedFlowCutGap.MeasuredAdaptivePrecision

/-! Parse the original graph and charge the control path through the total
weight, precision selection, scaling and comparison against the packed profile.
The existing family constructs the cuts after that comparison. -/
namespace DirectedFlowCutGap.MeasuredAdaptiveEdgeWire

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open RationalTunableEdgeFamily (family guardedFamily guardedFamilyUsing)
open RawNonnegativeRational (Code)
open MeasuredEdgeBudgetLookup (Entry pack selected lookup)
open UniversalEdgeBudgetProfile (choosePrecision)
open MeasuredAdaptiveBudgetArithmetic (total totalWidth totalBudget scaleWidth)

abbrev Catalogue := (n : Nat) → Vector Entry (n - 1)

def historyUsing {n : Nat} (table : Unit → Vector Entry (n - 1)) (A : Adjacency n) (w : Weights n) :
    Option (RationalWeakFamily.History (Edge n)) × Nat :=
  let mass := total A w
  let unit := BinaryRawRational.le Code.one mass.1
  if unit.1 then
    let profile := table ()
    let precision := MeasuredAdaptivePrecision.choose (n := n) profile mass.1
    let scaled := MeasuredAdaptiveBudgetArithmetic.scale precision.1 mass.1
    let before := lookup profile mass.1
    let after := lookup profile scaled.1
    let cap := BinaryNaturalOperations.add before.1 before.1
    let accepted := BinaryRawRational.le (Code.ofNat after.1) (Code.ofNat cap.1)
    let result := if accepted.1 then some (family precision.1 A w after.1) else none
    (result, mass.2 + unit.2 + precision.2 + scaled.2 + before.2 + after.2 + cap.2 + accepted.2 + 16)
  else (some (family 1 A w 0), mass.2 + unit.2 + 16)

private theorem unit_value (q : Code) : (BinaryRawRational.le Code.one q).1 = decide (1 ≤ q.value) := by
  apply Bool.eq_iff_iff.mpr
  rw [BinaryRawRational.le_value, Code.le_eq_true, Code.value_one, decide_eq_true_eq]

private theorem precision_pos {n : Nat} (table : Vector (Option RationalStrictBudget.Threshold) (n - 1)) (W : ℚ≥0) :
    0 < choosePrecision table W := by
  unfold choosePrecision
  split
  · exact Nat.one_pos
  · dsimp only
    split
    · exact Nat.one_pos
    · omega

theorem history_value {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (A : Adjacency n) (w : Weights n) :
    (historyUsing (fun _ => pack (table ())) A w).1 = RationalAdaptiveEdgeWire.historyUsing table A w := by
  by_cases small : originalTotal A w < 1
  · simp only [historyUsing, unit_value, decide_eq_true_eq, MeasuredAdaptiveBudgetArithmetic.total_value,
      ite_eq_right (not_le_of_gt small), RationalAdaptiveEdgeWire.historyUsing, ite_eq_left small]
  · have positive := precision_pos (table ()) (originalTotal A w)
    simp only [historyUsing, MeasuredAdaptiveBudgetArithmetic.total_value, Code.value_one,
      ite_eq_left (le_of_not_gt small), RationalAdaptiveEdgeWire.historyUsing, ite_eq_right small,
      MeasuredAdaptivePrecision.choose_value, MeasuredEdgeBudgetLookup.lookup_value,
      MeasuredAdaptiveBudgetArithmetic.scale_value, BinaryRawRational.le_value, Code.le_eq_true, Code.value_ofNat,
      Nat.cast_le, BinaryNaturalOperations.add_value, ← two_mul, guardedFamily, guardedFamilyUsing, ite_eq_left positive]

def controlBudget (n sourceWidth fieldWidth : Nat) : Nat :=
  let massWidth := totalWidth n sourceWidth
  let precisionWidth := massWidth + fieldWidth
  let scaledWidth := scaleWidth massWidth (2*precisionWidth+2)
  let queryWidth := scaledWidth + fieldWidth
  totalBudget n sourceWidth + BinaryRawRational.budget massWidth +
    MeasuredAdaptivePrecision.chargeBudget n precisionWidth + 3 * BinaryRawRational.budget scaledWidth +
    2 * (1 + (n - 1) * (BinaryRawRational.budget queryWidth + 3)) +
    (BinaryRawRational.budget n + 4) + BinaryRawRational.budget (n+1) + 24

private theorem fields_mono {entry : Entry} {a b : Nat} (fits : entry.fits a) (wider : a ≤ b) :
    entry.fits b := by
  cases entry with
  | never | always => trivial
  | finite endpoint _ => exact Code.bounded_mono fits wider

private theorem lookup_width {n : Nat} (table : Vector Entry (n - 1)) (q : Code) :
    (lookup table q).1.size ≤ n := by
  apply (BinaryNaturalOperations.size_le_self _).trans
  unfold lookup
  exact List.countP_le_length.trans (by simp)

theorem history_paid {n B C : Nat} (table : Unit → Vector Entry (n - 1)) (A : Adjacency n) (w : Weights n)
    (fits : ∀ u v : Fin n, StoredBounded w[u.val][v.val] B) (entries : ∀ i, (selected (table ()) i).fits C) :
    (historyUsing table A w).2 ≤ controlBudget n B C := by
  let M := totalWidth n B
  let P := M + C
  let S := scaleWidth M (2*P+2)
  let Q := S + C
  let mass := total A w
  let unit := BinaryRawRational.le Code.one mass.1
  let profile := table ()
  let precision := MeasuredAdaptivePrecision.choose (n := n) profile mass.1
  let scaled := MeasuredAdaptiveBudgetArithmetic.scale precision.1 mass.1
  have massWidth : mass.1.Bounded M := MeasuredAdaptiveBudgetArithmetic.total_width A w fits
  have massPaid : mass.2 ≤ totalBudget n B := MeasuredAdaptiveBudgetArithmetic.total_paid A w fits
  have unitPaid : unit.2 ≤ BinaryRawRational.budget M :=
    BinaryRawRational.le_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le _)) massWidth
  have precisionWidth : precision.1.size ≤ 2*P+2 :=
    MeasuredAdaptivePrecision.choose_width profile mass.1 (Code.bounded_mono massWidth (Nat.le_add_right M C))
      (fun i => fields_mono (entries i) (Nat.le_add_left C M))
  have precisionPaid : precision.2 ≤ MeasuredAdaptivePrecision.chargeBudget n P :=
    MeasuredAdaptivePrecision.choose_paid profile mass.1 (Code.bounded_mono massWidth (Nat.le_add_right M C))
      (fun i => fields_mono (entries i) (Nat.le_add_left C M))
  have scaledWidth : scaled.1.Bounded S :=
    MeasuredAdaptiveBudgetArithmetic.scale_width (BinaryNaturalOperations.ofNat_fit precisionWidth) massWidth
  have scaledPaid : scaled.2 ≤ 3 * BinaryRawRational.budget S + 8 :=
    MeasuredAdaptiveBudgetArithmetic.scale_paid (BinaryNaturalOperations.ofNat_fit precisionWidth) massWidth
  have entriesQ : ∀ i, (selected profile i).fits Q := fun i => fields_mono (entries i) (Nat.le_add_left C S)
  have massQ : M ≤ Q := by dsimp [Q,S,scaleWidth]; omega
  let before := lookup profile mass.1
  let after := lookup profile scaled.1
  have beforePaid : before.2 ≤ 1 + (n - 1) * (BinaryRawRational.budget Q + 3) :=
    MeasuredEdgeBudgetLookup.lookup_paid profile mass.1 (Code.bounded_mono massWidth massQ) entriesQ
  have afterPaid : after.2 ≤ 1 + (n - 1) * (BinaryRawRational.budget Q + 3) :=
    MeasuredEdgeBudgetLookup.lookup_paid profile scaled.1
      (Code.bounded_mono scaledWidth (Nat.le_add_right S C)) entriesQ
  let cap := BinaryNaturalOperations.add before.1 before.1
  let accepted := BinaryRawRational.le (Code.ofNat after.1) (Code.ofNat cap.1)
  have beforeSize : before.1.size ≤ n := lookup_width profile mass.1
  have afterSize : after.1.size ≤ n+1 := (lookup_width profile scaled.1).trans (Nat.le_succ n)
  have capSize : cap.1.size ≤ n+1 := by
    rw [show cap.1 = before.1 + before.1 from BinaryNaturalOperations.add_value _ _]
    apply Nat.size_le.mpr
    rw [pow_succ]
    have size := Nat.size_le.mp beforeSize
    omega
  have capPaid : cap.2 ≤ BinaryRawRational.budget n + 4 := BinaryNaturalOperations.add_paid beforeSize beforeSize
  have guardPaid : accepted.2 ≤ BinaryRawRational.budget (n+1) :=
    BinaryRawRational.le_paid (BinaryNaturalOperations.ofNat_fit afterSize) (BinaryNaturalOperations.ofNat_fit capSize)
  unfold historyUsing
  dsimp only
  split
  · change mass.2 + unit.2 + precision.2 + scaled.2 + before.2 + after.2 + cap.2 + accepted.2 + 16 ≤ _
    change _ ≤ totalBudget n B + BinaryRawRational.budget M + MeasuredAdaptivePrecision.chargeBudget n P +
      3 * BinaryRawRational.budget S + 2 * (1 + (n - 1) * (BinaryRawRational.budget Q + 3)) +
      (BinaryRawRational.budget n + 4) + BinaryRawRational.budget (n+1) + 24
    omega
  · change mass.2 + unit.2 + 16 ≤ _
    unfold controlBudget
    dsimp only
    change unit.2 ≤ BinaryRawRational.budget (totalWidth n B) at unitPaid
    omega

def draw (catalogue : Catalogue) (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none, parsed.2)
  | some ⟨n,A,w⟩ =>
    if 0 < n then
      let result := historyUsing (fun _ => catalogue n) A w
      (result.1.map (fun H => ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape⟩),
        parsed.2 + result.2)
    else (none, parsed.2)

theorem draw_value (catalogue : RationalAdaptiveEdgeWire.Catalogue) (source : Bits) (trials : Nat) (tape : Bits) :
    (draw (fun n => pack (catalogue n)) source trials tape).1 = RationalAdaptiveEdgeWire.draw catalogue source trials tape := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [draw, MeasuredRescaleWire.unpackPaid_value, decoded,
      RationalAdaptiveEdgeWire.draw_invalid decoded]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    by_cases positive : 0 < n
    · simp only [draw, MeasuredRescaleWire.unpackPaid_value, decoded, ite_eq_left positive,
        RationalAdaptiveEdgeWire.draw, RationalAdaptiveEdgeWire.prepare, Option.bind_some, Option.map_map, Function.comp_def]
      rw [history_value (fun _ => catalogue n) A w]
    · simp only [draw, MeasuredRescaleWire.unpackPaid_value, decoded, ite_eq_right positive,
        RationalAdaptiveEdgeWire.draw, RationalAdaptiveEdgeWire.prepare, Option.bind_some, Option.map_none]

theorem draw_control_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : Nat) (tape : Bits) :
    let catalogue : Catalogue := fun n => pack (UniversalEdgeBudgetProfile.build n)
    (draw catalogue source trials tape).2 ≤ MeasuredRescaleWire.unpackBudget n source.length +
      controlBudget n source.length (RationalEdgeBudgetThreshold.thresholdBits n) := by
  have parsePaid := MeasuredRescaleWire.unpackPaid_paid source
  rw [MeasuredRescaleWire.unpackPaid_value, decoded] at parsePaid
  have fields := (MeasuredRescaleWire.unpack_fields decoded).2
  have paid := history_paid (fun _ => pack (UniversalEdgeBudgetProfile.build n)) A w fields
    (MeasuredEdgeBudgetLookup.selected_profile_fits n)
  simp only [draw, MeasuredRescaleWire.unpackPaid_value, decoded]
  split
  · exact Nat.add_le_add parsePaid paid
  · exact parsePaid.trans (Nat.le_add_right _ _)

end DirectedFlowCutGap.MeasuredAdaptiveEdgeWire
