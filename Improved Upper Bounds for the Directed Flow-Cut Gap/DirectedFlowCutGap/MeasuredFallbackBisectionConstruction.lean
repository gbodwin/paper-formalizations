import DirectedFlowCutGap.MeasuredFallbackIndexedConstruction

/-! Account for the reached binary control of the exact factor search while
preserving its trial ledger and the full literal result. -/
namespace DirectedFlowCutGap.MeasuredFallbackBisectionConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackFactorSearch (runWithBinarySearch runWithIndexedCoordinates
  runWithBinarySearch_shape runWithBinarySearch_setup_paid)
open MeasuredFallbackIndexedConstruction (ordinaryWithFactor processedWithFactor)
open MeasuredFactorBisectionControl (searchBudget)

private theorem factor_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithBinarySearch A w).factor = (runWithIndexedCoordinates A w).factor :=
  congrArg Prod.fst (runWithBinarySearch_shape A w)

private theorem trial_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithBinarySearch A w).trialWork = (runWithIndexedCoordinates A w).trialWork :=
  congrArg (fun (result : Nat × Nat × Nat) => result.2.2) (runWithBinarySearch_shape A w)

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (runWithBinarySearch A w)

theorem ordinary_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.ordinary_value]
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,factor_value]

def processed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (MeasuredFallbackFactorSearch.runWithBinarySearchFlags A)

theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithBinarySearch A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithIndexedCoordinates A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_value]

private theorem setup_le {base current prior trial history allowance : Nat} (paid : current ≤ prior+allowance) :
    base+current+trial+history ≤ base+prior+trial+history+allowance := by omega

theorem ordinary_delta {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).recorded ≤ (MeasuredFallbackIndexedConstruction.ordinary A w).recorded+searchBudget n := by
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,
    Result.recorded,factor_value,trial_value]
  exact setup_le (runWithBinarySearch_setup_paid A w)

theorem processed_delta {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).recorded ≤ (MeasuredFallbackIndexedConstruction.processed A w).recorded+searchBudget n := by
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let binary := runWithBinarySearch A adjusted
  let old := runWithIndexedCoordinates A adjusted
  let fee := (MeasuredFallbackProcessedWeights.build w).2
  change fee+binary.setup+binary.trialWork+
      (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (binary.factor : ℚ≥0)).2.recorded ≤
    fee+old.setup+old.trialWork+
      (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (old.factor : ℚ≥0)).2.recorded+
      searchBudget n
  have factor : binary.factor = old.factor := factor_value A adjusted
  have trials : binary.trialWork = old.trialWork := trial_value A adjusted
  rw [factor,trials]
  exact setup_le (runWithBinarySearch_setup_paid A adjusted)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processed A w) (fun _ => ordinary A w)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl) (processed_value A w) (ordinary_value A w)

def budget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  MeasuredFallbackIndexedConstruction.budget A w width+searchBudget n

theorem cuts_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).recorded ≤ budget A w width := by
  have processedPaid := (processed_delta A w).trans
    (Nat.add_le_add_right (MeasuredFallbackIndexedConstruction.processed_paid A w fit) _)
  have originalPaid := (ordinary_delta A w).trans
    (Nat.add_le_add_right (MeasuredFallbackIndexedConstruction.ordinary_paid A w fit) _)
  have selected := MeasuredFallbackIndexedConstruction.select_paid A w (fun _ => processed A w)
    (fun _ => ordinary A w) processedPaid originalPaid
  simpa only [cuts,budget,MeasuredFallbackIndexedConstruction.budget,max_add_add_right] using selected

private def fallback : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w => let result := cuts A w; (result.cuts,result.recorded)

def drawSource (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork fallback source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

theorem drawSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSource source tape).2=0 := by
  simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
    MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,invalid,Option.map_none]

def sourceBudget (length : Nat) : Nat :=
  MeasuredFallbackIndexedConstruction.sourceBudget length+searchBudget length

theorem drawSource_paid (source tape : Bits) : (drawSource source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [drawSource_invalid decoded]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    have dim := (MeasuredRescaleWire.unpack_fields decoded).1
    have paid := MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid fallback (tape := tape) decoded (cuts_paid A w
      (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))
    exact paid.trans (Nat.add_le_add (MeasuredFallbackIndexedConstruction.budget_le decoded)
      (MeasuredFactorBisectionControl.searchBudget_mono dim))

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackBisectionConstruction
