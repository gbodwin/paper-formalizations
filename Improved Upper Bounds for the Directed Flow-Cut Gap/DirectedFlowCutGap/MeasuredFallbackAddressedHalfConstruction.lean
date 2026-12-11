import DirectedFlowCutGap.MeasuredFallbackBisectionConstruction

/-! Run the addressed midpoint shift inside the reached original literal
fallback on both the ordinary and the processed-weight branches. -/
namespace DirectedFlowCutGap.MeasuredFallbackAddressedHalfConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackFactorSearch (runWithAddressedHalf runWithAddressedHalfFlags runWithIndexedCoordinates)
open MeasuredFallbackIndexedConstruction (ordinaryWithFactor processedWithFactor)
open MeasuredFactorBisectionControl (addressedSearchBudget)

private theorem indexed_shape {n : Nat} (A : Adjacency n) (w : Weights n) :
    let reached := runWithAddressedHalf A w
    let indexed := runWithIndexedCoordinates A w
    (reached.factor,reached.calls,reached.trialWork) = (indexed.factor,indexed.calls,indexed.trialWork) :=
  (MeasuredFallbackFactorSearch.runWithAddressedHalf_shape A w).trans
    (MeasuredFallbackFactorSearch.runWithBinarySearch_shape A w)

private theorem factor_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithAddressedHalf A w).factor = (runWithIndexedCoordinates A w).factor :=
  congrArg Prod.fst (indexed_shape A w)

private theorem trial_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithAddressedHalf A w).trialWork = (runWithIndexedCoordinates A w).trialWork :=
  congrArg (fun (result : Nat × Nat × Nat) => result.2.2) (indexed_shape A w)

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (runWithAddressedHalf A w)

theorem ordinary_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.ordinary_value]
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,factor_value]

def processed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (runWithAddressedHalfFlags A)

theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithAddressedHalf A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithIndexedCoordinates A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_value]

private theorem setup_le {base current prior trial history allowance : Nat} (paid : current ≤ prior+allowance) :
    base+current+trial+history ≤ base+prior+trial+history+allowance := by omega

theorem ordinary_delta {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).recorded ≤ (MeasuredFallbackIndexedConstruction.ordinary A w).recorded+addressedSearchBudget n := by
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,Result.recorded,
    factor_value,trial_value]
  exact setup_le (MeasuredFallbackFactorSearch.runWithAddressedHalf_setup_paid A w)

theorem processed_delta {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).recorded ≤ (MeasuredFallbackIndexedConstruction.processed A w).recorded+addressedSearchBudget n := by
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let reached := runWithAddressedHalf A adjusted
  let prior := runWithIndexedCoordinates A adjusted
  let fee := (MeasuredFallbackProcessedWeights.build w).2
  change fee+reached.setup+reached.trialWork+
      (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (reached.factor : ℚ≥0)).2.recorded ≤
    fee+prior.setup+prior.trialWork+
      (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (prior.factor : ℚ≥0)).2.recorded+
      addressedSearchBudget n
  have factor : reached.factor = prior.factor := factor_value A adjusted
  have trials : reached.trialWork = prior.trialWork := trial_value A adjusted
  rw [factor,trials]
  exact setup_le (MeasuredFallbackFactorSearch.runWithAddressedHalf_setup_paid A adjusted)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processed A w) (fun _ => ordinary A w)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl) (processed_value A w) (ordinary_value A w)

def budget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  MeasuredFallbackIndexedConstruction.budget A w width+addressedSearchBudget n

theorem cuts_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).recorded ≤ budget A w width := by
  have processedPaid := (processed_delta A w).trans
    (Nat.add_le_add_right (MeasuredFallbackIndexedConstruction.processed_paid A w fit) _)
  have ordinaryPaid := (ordinary_delta A w).trans
    (Nat.add_le_add_right (MeasuredFallbackIndexedConstruction.ordinary_paid A w fit) _)
  have selected := MeasuredFallbackIndexedConstruction.select_paid A w (fun _ => processed A w)
    (fun _ => ordinary A w) processedPaid ordinaryPaid
  simpa only [cuts,budget,MeasuredFallbackIndexedConstruction.budget,max_add_add_right] using selected

private def fallback : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w => let result := cuts A w; (result.cuts,result.recorded)

def drawSource (source tape : Bits) := MeasuredGuardedAlignedDraw.drawSourceWithWork fallback source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

def sourceBudget (length : Nat) : Nat :=
  MeasuredFallbackIndexedConstruction.sourceBudget length+addressedSearchBudget length

theorem drawSource_paid (source tape : Bits) : (drawSource source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
      MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_none]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    have dim := (MeasuredRescaleWire.unpack_fields decoded).1
    have paid := MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid fallback (tape := tape) decoded (cuts_paid A w
      (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))
    exact paid.trans (Nat.add_le_add (MeasuredFallbackIndexedConstruction.budget_le decoded)
      (MeasuredFactorBisectionControl.addressedSearchBudget_mono dim))

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackAddressedHalfConstruction
