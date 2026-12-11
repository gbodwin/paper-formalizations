import DirectedFlowCutGap.MeasuredFallbackBisectionConstruction

/-! Share the actual original literal fallback between exact refinements
of the bisection control, on both the ordinary and processed branches. -/
namespace DirectedFlowCutGap.MeasuredFallbackSearchConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackFactorSearch
  (SearchControl runWithControl runWithControlFlags runWithIndexedCoordinates)
open MeasuredFallbackIndexedConstruction (ordinaryWithFactor processedWithFactor)

private theorem factor_value (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithControl control A w).factor = (runWithIndexedCoordinates A w).factor :=
  congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithControl_shape control A w)

private theorem trial_value (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithControl control A w).trialWork = (runWithIndexedCoordinates A w).trialWork :=
  congrArg (fun (result : Nat × Nat × Nat) => result.2.2) (MeasuredFallbackFactorSearch.runWithControl_shape control A w)

def ordinary (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (runWithControl control A w)

theorem ordinary_value (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary control A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.ordinary_value]
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,factor_value control]

def processed (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (runWithControlFlags control A)

theorem processed_value (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed control A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithControl control A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithIndexedCoordinates A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_value control]

private theorem setup_le {base current prior trial history allowance : Nat} (paid : current ≤ prior+allowance) :
    base+current+trial+history ≤ base+prior+trial+history+allowance := by omega

theorem ordinary_delta (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary control A w).recorded ≤ (MeasuredFallbackIndexedConstruction.ordinary A w).recorded+control.budget n := by
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,Result.recorded,
    factor_value control,trial_value control]
  exact setup_le (MeasuredFallbackFactorSearch.runWithControl_setup_paid control A w)

theorem processed_delta (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed control A w).recorded ≤ (MeasuredFallbackIndexedConstruction.processed A w).recorded+control.budget n := by
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let reached := runWithControl control A adjusted
  let prior := runWithIndexedCoordinates A adjusted
  let fee := (MeasuredFallbackProcessedWeights.build w).2
  change fee+reached.setup+reached.trialWork+
      (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (reached.factor : ℚ≥0)).2.recorded ≤
    fee+prior.setup+prior.trialWork+
      (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (prior.factor : ℚ≥0)).2.recorded+
      control.budget n
  have factor : reached.factor = prior.factor := factor_value control A adjusted
  have trials : reached.trialWork = prior.trialWork := trial_value control A adjusted
  rw [factor,trials]
  exact setup_le (MeasuredFallbackFactorSearch.runWithControl_setup_paid control A adjusted)

def cuts (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processed control A w) (fun _ => ordinary control A w)

theorem cuts_value (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts control A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl) (processed_value control A w) (ordinary_value control A w)

def budget (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  MeasuredFallbackIndexedConstruction.budget A w width+control.budget n

theorem cuts_paid (control : SearchControl) {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts control A w).recorded ≤ budget control A w width := by
  have processedPaid := (processed_delta control A w).trans
    (Nat.add_le_add_right (MeasuredFallbackIndexedConstruction.processed_paid A w fit) _)
  have ordinaryPaid := (ordinary_delta control A w).trans
    (Nat.add_le_add_right (MeasuredFallbackIndexedConstruction.ordinary_paid A w fit) _)
  have selected := MeasuredFallbackIndexedConstruction.select_paid A w (fun _ => processed control A w)
    (fun _ => ordinary control A w) processedPaid ordinaryPaid
  simpa only [cuts,budget,MeasuredFallbackIndexedConstruction.budget,max_add_add_right] using selected

private def fallback (control : SearchControl) : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w => let result := cuts control A w; (result.cuts,result.recorded)

def drawSource (control : SearchControl) (source tape : Bits) := MeasuredGuardedAlignedDraw.drawSourceWithWork (fallback control) source tape

theorem drawSource_value (control : SearchControl) (source tape : Bits) :
    (drawSource control source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ (cuts_value control)

def sourceBudget (control : SearchControl) (length : Nat) : Nat :=
  MeasuredFallbackIndexedConstruction.sourceBudget length+control.budget length

theorem drawSource_paid (control : SearchControl) (source tape : Bits) : (drawSource control source tape).2 ≤ sourceBudget control source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
      MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_none]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    have dim := (MeasuredRescaleWire.unpack_fields decoded).1
    have paid := MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid (fallback control) (tape := tape) decoded (cuts_paid control A w
      (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))
    exact paid.trans (Nat.add_le_add (MeasuredFallbackIndexedConstruction.budget_le decoded)
      (control.budget_mono dim))

theorem drawSource_total_paid (control : SearchControl) (source tape : Bits) :
    let result := drawSource control source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget control source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value control source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid control source tape)

end DirectedFlowCutGap.MeasuredFallbackSearchConstruction
