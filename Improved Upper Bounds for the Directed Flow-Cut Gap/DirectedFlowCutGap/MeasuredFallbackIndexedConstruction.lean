import DirectedFlowCutGap.MeasuredFallbackCoordinateConstruction

/-! Retain the checked trial address work in both literal fallback paths. -/
namespace DirectedFlowCutGap.MeasuredFallbackIndexedConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackFactorSearch
  (runWithCoordinates runWithIndexedCoordinates indexedTrialAllowance runWithIndexedCoordinates_setup
    runWithIndexedCoordinates_decisions runWithIndexedCoordinates_trialWork_delta)

private theorem factor_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithIndexedCoordinates A w).factor = (runWithCoordinates A w).factor :=
  congrArg Prod.fst (runWithIndexedCoordinates_decisions A w)

def ordinaryWithFactor {n : Nat} (A : Adjacency n) (w : Weights n)
    (factor : MeasuredFallbackFactorSearch.Result) : Result n :=
  let history := MeasuredFallbackBinaryHistory.original A w factor.factor
  ⟨history.1.cuts,0,factor.setup,factor.trialWork,history.2.recorded⟩

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (runWithIndexedCoordinates A w)

theorem ordinary_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackCoordinateConstruction.ordinary_value]
  simp only [ordinary,ordinaryWithFactor,MeasuredFallbackCoordinateConstruction.ordinary,factor_value]

def processedWithFactor {n : Nat} (A : Adjacency n) (w : Weights n)
    (choose : ∀ adjusted : Weights n, (support : MeasuredFallbackCheckedSupport.Data n) →
      (flags : Adjacency n) →
      (∀ s t : Fin n, flags[s.val][t.val] = decide (RationalEdgeDecomposition.originalWeight A adjusted (s,t)=0)) →
      MeasuredFallbackFactorSearch.Result) : Result n :=
  let adjusted := MeasuredFallbackProcessedWeights.build w
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A adjusted.1
  let factor := choose adjusted.1 stored.1 stored.2 (MeasuredFallbackCheckedSupport.flags_value A adjusted.1)
  let history := MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted.1 stored.1.zero (factor.factor : ℚ≥0)
  ⟨history.1.cuts,adjusted.2,factor.setup,factor.trialWork,history.2.recorded⟩

def processed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (MeasuredFallbackFactorSearch.runWithIndexedCoordinateFlags A)

theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackCoordinateConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithIndexedCoordinates A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithCoordinates A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_value]

private theorem trial_le {base current prior history allowance : Nat} (paid : current ≤ prior+allowance) :
    base+current+history ≤ base+prior+history+allowance := by omega

def ordinaryBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  MeasuredFallbackCoordinateConstruction.ordinaryBudget A w inputWidth+indexedTrialAllowance A w

theorem ordinary_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    (ordinary A w).recorded ≤ ordinaryBudget A w inputWidth := by
  have derived : (ordinary A w).recorded ≤
      (MeasuredFallbackCoordinateConstruction.ordinary A w).recorded+indexedTrialAllowance A w := by
    simp only [ordinary,ordinaryWithFactor,MeasuredFallbackCoordinateConstruction.ordinary,Result.recorded,
      factor_value,runWithIndexedCoordinates_setup,Nat.zero_add]
    exact trial_le (runWithIndexedCoordinates_trialWork_delta A w)
  exact derived.trans (Nat.add_le_add_right (MeasuredFallbackCoordinateConstruction.ordinary_paid A w fit) _)

def processedBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  MeasuredFallbackCoordinateConstruction.processedBudget A w inputWidth+
    indexedTrialAllowance A (RationalLargeBudgetEdgeFamily.processed w)

theorem processed_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    (processed A w).recorded ≤ processedBudget A w inputWidth := by
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let selected := runWithIndexedCoordinates A adjusted
  let original := runWithCoordinates A adjusted
  let fee := (MeasuredFallbackProcessedWeights.build w).2
  have derived : (processed A w).recorded ≤ (MeasuredFallbackCoordinateConstruction.processed A w).recorded+
      indexedTrialAllowance A adjusted := by
    simp only [processed,processedWithFactor,MeasuredFallbackCoordinateConstruction.processed,Result.recorded,MeasuredFallbackProcessedWeights.build_value]
    change fee+selected.setup+selected.trialWork+
        (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (selected.factor : ℚ≥0)).2.recorded ≤
      fee+original.setup+original.trialWork+
        (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (original.factor : ℚ≥0)).2.recorded+
          indexedTrialAllowance A adjusted
    have factor : selected.factor = original.factor := factor_value A adjusted
    have setup : selected.setup = original.setup := runWithIndexedCoordinates_setup A adjusted
    rw [factor,setup]
    exact trial_le (runWithIndexedCoordinates_trialWork_delta A adjusted)
  exact derived.trans (Nat.add_le_add_right (MeasuredFallbackCoordinateConstruction.processed_paid A w fit) _)

def select {n : Nat} (A : Adjacency n) (w : Weights n)
    (onProcessed onOrdinary : Unit → Result n) : Result n :=
  MeasuredFallbackFamilyDispatch.select A w (fun C => ⟨C,0,0,0,0⟩) onProcessed onOrdinary

theorem select_paid {n adjustedBudget originalBudget : Nat} (A : Adjacency n) (w : Weights n)
    (onProcessed onOrdinary : Unit → Result n)
    (adjusted : (onProcessed ()).recorded ≤ adjustedBudget) (original : (onOrdinary ()).recorded ≤ originalBudget) :
    (select A w onProcessed onOrdinary).recorded ≤ max originalBudget adjustedBudget := by
  have originalPaid := original.trans (le_max_left _ adjustedBudget)
  have adjustedPaid := adjusted.trans (le_max_right originalBudget _)
  dsimp only [select,MeasuredFallbackFamilyDispatch.select]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · cases RationalResidualGuardedEdgeFamily.singleton A w with
      | some X => exact Nat.zero_le _
      | none =>
        dsimp only
        split
        · exact adjustedPaid
        · split
          · exact adjustedPaid
          · exact originalPaid

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  select A w (fun _ => processed A w) (fun _ => ordinary A w)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl) (processed_value A w) (ordinary_value A w)

def budget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  max (ordinaryBudget A w width) (processedBudget A w width)

theorem cuts_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).recorded ≤ budget A w width :=
  select_paid A w _ _ (processed_paid A w fit) (ordinary_paid A w fit)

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
  MeasuredFallbackCoordinateConstruction.sourceBudget length+
    (length.log2+1)*MeasuredFallbackCoordinateReads.budget (length*length) (length*length)

theorem budget_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    budget A w source.length ≤ sourceBudget source.length := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have prior := MeasuredFallbackCoordinateConstruction.typed_budget_le decoded
  have original : MeasuredFallbackCoordinateConstruction.ordinaryBudget A w source.length ≤
      MeasuredFallbackCoordinateConstruction.sourceBudget source.length := (le_max_left ..).trans prior
  have processed : MeasuredFallbackCoordinateConstruction.processedBudget A w source.length ≤
      MeasuredFallbackCoordinateConstruction.sourceBudget source.length := (le_max_right ..).trans prior
  exact max_le (Nat.add_le_add original (MeasuredFallbackFactorSearch.indexedTrialAllowance_le A w dim))
    (Nat.add_le_add processed (MeasuredFallbackFactorSearch.indexedTrialAllowance_le A _ dim))

theorem drawSource_paid (source tape : Bits) :
    (drawSource source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [drawSource_invalid decoded]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    have paid := MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid fallback (tape := tape) decoded (cuts_paid A w
      (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))
    exact paid.trans (budget_le decoded)

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackIndexedConstruction
