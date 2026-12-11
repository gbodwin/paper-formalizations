import DirectedFlowCutGap.MeasuredFallbackIndexedConstruction
import DirectedFlowCutGap.MeasuredRawFactorSearch

/-! Route raw factor words through the ordinary and processed original-wire
fallbacks. Preserve the exact fallback and bound the new oracle ledger. -/
namespace DirectedFlowCutGap.MeasuredFallbackRawFactorConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackIndexedConstruction (ordinaryWithFactor processedWithFactor)
open MeasuredFallbackFactorSearch (runWithIndexedCoordinates)
open MeasuredRawFactorSearch (run runWithFlags trialBudget)

private theorem factor_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).factor = (runWithIndexedCoordinates A w).factor :=
  (congrArg Prod.fst (MeasuredRawFactorSearch.run_shape A w)).trans
    (congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithBinarySearch_shape A w))

def ordinary {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (run A w)

theorem ordinary_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.ordinary_value]
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,factor_value]

def processed {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (runWithFlags A)

theorem processed_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((run A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithIndexedCoordinates A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_value]

private def controlBudget (width : ℕ) : ℕ :=
  MeasuredFactorBisectionControl.searchBudget width+AddressedBisectionScheduler.searchBudget width

private theorem setup_paid {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).setup ≤ (runWithIndexedCoordinates A w).setup+controlBudget n :=
  (MeasuredRawFactorSearch.run_setup_paid A w).trans
    ((Nat.add_le_add_right (MeasuredFallbackFactorSearch.runWithBinarySearch_setup_paid A w) _).trans_eq
      (Nat.add_assoc ..))

private theorem ordinary_trial_le {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) :
    trialBudget A w (MeasuredFallbackBinaryConstruction.ordinaryWidth n width) ≤
      MeasuredFallbackIndexedConstruction.ordinaryBudget A w width := by
  simp only [trialBudget,Nat.mul_add,MeasuredFallbackIndexedConstruction.ordinaryBudget,
    MeasuredFallbackCoordinateConstruction.ordinaryBudget,MeasuredFallbackCheckedConstruction.ordinaryBudget,
    MeasuredFallbackBinaryConstruction.ordinaryBudget,MeasuredFallbackConstruction.factorBudget,
    MeasuredFallbackFactorSearch.indexedTrialAllowance]
  omega

private theorem processed_trial_le {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) :
    trialBudget A (RationalLargeBudgetEdgeFamily.processed w) (MeasuredFallbackCheckedConstruction.processedWidth n width) ≤
      MeasuredFallbackIndexedConstruction.processedBudget A w width := by
  simp only [trialBudget,Nat.mul_add,MeasuredFallbackIndexedConstruction.processedBudget,
    MeasuredFallbackCoordinateConstruction.processedBudget,MeasuredFallbackCheckedConstruction.processedBudget,
    MeasuredFallbackConstruction.processedBudget,MeasuredFallbackConstruction.factorBudget,
    MeasuredFallbackCheckedConstruction.processedWidth,MeasuredFallbackFactorSearch.indexedTrialAllowance]
  omega

theorem ordinary_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (ordinary A w).recorded ≤ 2*MeasuredFallbackIndexedConstruction.ordinaryBudget A w width+controlBudget n := by
  let bound := MeasuredFallbackBinaryConstruction.ordinaryWidth n width
  have positive : 1 ≤ bound :=
    (show 1 ≤ MeasuredFallbackBinaryHistory.controlWidth n by unfold MeasuredFallbackBinaryHistory.controlWidth; omega).trans
      (le_max_right ..)
  have dimension : n ≤ bound := (le_max_right width n).trans (le_max_left ..)
  have fields (e : Edge n) : StoredBounded w[e.1.val][e.2.val] bound :=
    BinaryFractionalWalkBounds.stored_mono (fit e) ((le_max_left width n).trans (le_max_left ..))
  have capacity : (RationalInstanceEdgeFactor.endpointCap A w).size ≤ bound :=
    (Nat.size_le.mpr (RationalInstanceEdgeFactor.endpointCap A w).lt_two_pow_self).trans
      ((RationalInstanceEdgeFactor.endpointCap_le_vertices A w).trans dimension)
  have trial := (MeasuredRawFactorSearch.run_trial_paid A w positive capacity fields).trans (ordinary_trial_le A w width)
  have prior := MeasuredFallbackIndexedConstruction.ordinary_paid A w fit
  have setup := setup_paid A w
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,Result.recorded,
    factor_value,Nat.zero_add] at prior ⊢
  omega

theorem processed_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (processed A w).recorded ≤ 2*MeasuredFallbackIndexedConstruction.processedBudget A w width+controlBudget n := by
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let bound := MeasuredFallbackCheckedConstruction.processedWidth n width
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let reached := run A adjusted
  let prior := runWithIndexedCoordinates A adjusted
  let fee := (MeasuredFallbackProcessedWeights.build w).2
  have lower : 2*n+2 ≤ bound := (le_max_left (2*n+2) width).trans (Nat.le_add_right ..)
  have positive : 1 ≤ bound := (by omega : 1 ≤ 2*n+2).trans lower
  have dimension : n ≤ bound := (by omega : n ≤ 2*n+2).trans lower
  have capacity : (RationalInstanceEdgeFactor.endpointCap A adjusted).size ≤ bound :=
    (Nat.size_le.mpr (RationalInstanceEdgeFactor.endpointCap A adjusted).lt_two_pow_self).trans
      ((RationalInstanceEdgeFactor.endpointCap_le_vertices A adjusted).trans dimension)
  have fields := (MeasuredFallbackProcessedWeights.build_paid w fit).1
  rw [MeasuredFallbackProcessedWeights.build_value] at fields
  have trial : reached.trialWork ≤ MeasuredFallbackIndexedConstruction.processedBudget A w width :=
    (MeasuredRawFactorSearch.run_trial_paid A adjusted positive capacity fields).trans (processed_trial_le A w width)
  have setup : reached.setup ≤ prior.setup+controlBudget n := setup_paid A adjusted
  have factor : reached.factor = prior.factor := factor_value A adjusted
  have baseline := MeasuredFallbackIndexedConstruction.processed_paid A w fit
  simp only [processed,MeasuredFallbackIndexedConstruction.processed,processedWithFactor,Result.recorded,
    MeasuredFallbackProcessedWeights.build_value] at baseline ⊢
  change fee+reached.setup+reached.trialWork+
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (reached.factor : ℚ≥0)).2.recorded ≤ _
  change fee+prior.setup+prior.trialWork+
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (prior.factor : ℚ≥0)).2.recorded ≤ _ at baseline
  rw [factor]
  omega

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processed A w) (fun _ => ordinary A w)

theorem cuts_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl) (processed_value A w) (ordinary_value A w)

def budget {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  2*MeasuredFallbackIndexedConstruction.budget A w width+controlBudget n

theorem cuts_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).recorded ≤ budget A w width := by
  have ordinaryFits : MeasuredFallbackIndexedConstruction.ordinaryBudget A w width ≤
      MeasuredFallbackIndexedConstruction.budget A w width := le_max_left ..
  have processedFits : MeasuredFallbackIndexedConstruction.processedBudget A w width ≤
      MeasuredFallbackIndexedConstruction.budget A w width := le_max_right ..
  have selected := MeasuredFallbackIndexedConstruction.select_paid A w (fun _ => processed A w)
    (fun _ => ordinary A w)
    ((processed_paid A w fit).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 processedFits) _))
    ((ordinary_paid A w fit).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ordinaryFits) _))
  simpa only [cuts,budget,max_self] using selected

private def fallback : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w => let result := cuts A w; (result.cuts,result.recorded)

def drawSource (source tape : Bits) := MeasuredGuardedAlignedDraw.drawSourceWithWork fallback source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

def sourceBudget (length : ℕ) : ℕ :=
  2*MeasuredFallbackIndexedConstruction.sourceBudget length+controlBudget length

theorem drawSource_paid (source tape : Bits) : (drawSource source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
      MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_none]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    have dim := (MeasuredRescaleWire.unpack_fields decoded).1
    have paid := MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid fallback (tape := tape) decoded
      (cuts_paid A w (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))
    have sizing := Nat.mul_le_mul_left 2 (MeasuredFallbackIndexedConstruction.budget_le decoded)
    exact paid.trans (Nat.add_le_add sizing (Nat.add_le_add
      (MeasuredFactorBisectionControl.searchBudget_mono dim) (AddressedBisectionScheduler.searchBudget_mono dim)))

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackRawFactorConstruction
