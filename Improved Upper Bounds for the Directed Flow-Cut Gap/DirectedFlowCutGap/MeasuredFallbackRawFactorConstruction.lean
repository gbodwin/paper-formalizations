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
open MeasuredRawFactorSearch (Oracle runWithOracle runWithOracleFlags trialBudget reconstructing decisionOnly)

private theorem factor_value (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (runWithOracle oracle A w).factor = (runWithIndexedCoordinates A w).factor :=
  (congrArg Prod.fst (MeasuredRawFactorSearch.runWithOracle_shape oracle A w)).trans
    (congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithBinarySearch_shape A w))

def ordinaryWithOracle (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (runWithOracle oracle A w)

theorem ordinaryWithOracle_value (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinaryWithOracle oracle A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.ordinary_value]
  simp only [ordinaryWithOracle,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,factor_value oracle]

def processedWithOracle (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (runWithOracleFlags oracle A)

theorem processedWithOracle_value (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processedWithOracle oracle A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithOracle oracle A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithIndexedCoordinates A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_value oracle]

private def controlBudget (width : ℕ) : ℕ :=
  MeasuredFactorBisectionControl.searchBudget width+AddressedBisectionScheduler.searchBudget width

private theorem setup_paid (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (runWithOracle oracle A w).setup ≤ (runWithIndexedCoordinates A w).setup+controlBudget n :=
  (MeasuredRawFactorSearch.runWithOracle_setup_paid oracle A w).trans
    ((Nat.add_le_add_right (MeasuredFallbackFactorSearch.runWithBinarySearch_setup_paid A w) _).trans_eq
      (Nat.add_assoc ..))

private theorem ordinary_trial_le {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) :
    trialBudget A w (MeasuredFallbackBinaryConstruction.ordinaryWidth n width) ≤
      MeasuredFallbackIndexedConstruction.ordinaryBudget A w width := by
  simp only [trialBudget,MeasuredRawFactorSearch.oracleTrialBudget,reconstructing,Nat.mul_add,MeasuredFallbackIndexedConstruction.ordinaryBudget,
    MeasuredFallbackCoordinateConstruction.ordinaryBudget,MeasuredFallbackCheckedConstruction.ordinaryBudget,
    MeasuredFallbackBinaryConstruction.ordinaryBudget,MeasuredFallbackConstruction.factorBudget,
    MeasuredFallbackFactorSearch.indexedTrialAllowance]
  omega

private theorem processed_trial_le {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) :
    trialBudget A (RationalLargeBudgetEdgeFamily.processed w) (MeasuredFallbackCheckedConstruction.processedWidth n width) ≤
      MeasuredFallbackIndexedConstruction.processedBudget A w width := by
  simp only [trialBudget,MeasuredRawFactorSearch.oracleTrialBudget,reconstructing,Nat.mul_add,MeasuredFallbackIndexedConstruction.processedBudget,
    MeasuredFallbackCoordinateConstruction.processedBudget,MeasuredFallbackCheckedConstruction.processedBudget,
    MeasuredFallbackConstruction.processedBudget,MeasuredFallbackConstruction.factorBudget,
    MeasuredFallbackCheckedConstruction.processedWidth,MeasuredFallbackFactorSearch.indexedTrialAllowance]
  omega

theorem ordinaryWithOracle_paid (oracle : Oracle) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (ordinaryWithOracle oracle A w).recorded ≤ 2*MeasuredFallbackIndexedConstruction.ordinaryBudget A w width+controlBudget n := by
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
  have trial := (MeasuredRawFactorSearch.runWithOracle_trial_paid oracle A w positive capacity fields).trans
    ((MeasuredRawFactorSearch.oracleTrialBudget_le oracle A w bound).trans (ordinary_trial_le A w width))
  have prior := MeasuredFallbackIndexedConstruction.ordinary_paid A w fit
  have setup := setup_paid oracle A w
  simp only [ordinaryWithOracle,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,Result.recorded,
    factor_value oracle,Nat.zero_add] at prior ⊢
  omega

theorem processedWithOracle_paid (oracle : Oracle) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (processedWithOracle oracle A w).recorded ≤ 2*MeasuredFallbackIndexedConstruction.processedBudget A w width+controlBudget n := by
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let bound := MeasuredFallbackCheckedConstruction.processedWidth n width
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let reached := runWithOracle oracle A adjusted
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
    (MeasuredRawFactorSearch.runWithOracle_trial_paid oracle A adjusted positive capacity fields).trans
      ((MeasuredRawFactorSearch.oracleTrialBudget_le oracle A adjusted bound).trans (processed_trial_le A w width))
  have setup : reached.setup ≤ prior.setup+controlBudget n := setup_paid oracle A adjusted
  have factor : reached.factor = prior.factor := factor_value oracle A adjusted
  have baseline := MeasuredFallbackIndexedConstruction.processed_paid A w fit
  simp only [processedWithOracle,MeasuredFallbackIndexedConstruction.processed,processedWithFactor,Result.recorded,
    MeasuredFallbackProcessedWeights.build_value] at baseline ⊢
  change fee+reached.setup+reached.trialWork+
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (reached.factor : ℚ≥0)).2.recorded ≤ _
  change fee+prior.setup+prior.trialWork+
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (prior.factor : ℚ≥0)).2.recorded ≤ _ at baseline
  rw [factor]
  omega

def cutsWithOracle (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processedWithOracle oracle A w) (fun _ => ordinaryWithOracle oracle A w)

theorem cutsWithOracle_value (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (cutsWithOracle oracle A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl) (processedWithOracle_value oracle A w) (ordinaryWithOracle_value oracle A w)

def budget {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  2*MeasuredFallbackIndexedConstruction.budget A w width+controlBudget n

theorem cutsWithOracle_paid (oracle : Oracle) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cutsWithOracle oracle A w).recorded ≤ budget A w width := by
  have ordinaryFits : MeasuredFallbackIndexedConstruction.ordinaryBudget A w width ≤
      MeasuredFallbackIndexedConstruction.budget A w width := le_max_left ..
  have processedFits : MeasuredFallbackIndexedConstruction.processedBudget A w width ≤
      MeasuredFallbackIndexedConstruction.budget A w width := le_max_right ..
  have selected := MeasuredFallbackIndexedConstruction.select_paid A w (fun _ => processedWithOracle oracle A w)
    (fun _ => ordinaryWithOracle oracle A w)
    ((processedWithOracle_paid oracle A w fit).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 processedFits) _))
    ((ordinaryWithOracle_paid oracle A w fit).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ordinaryFits) _))
  simpa only [cutsWithOracle,budget,max_self] using selected

private def fallback (oracle : Oracle) : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w => let result := cutsWithOracle oracle A w; (result.cuts,result.recorded)

def drawSourceWithOracle (oracle : Oracle) (source tape : Bits) := MeasuredGuardedAlignedDraw.drawSourceWithWork (fallback oracle) source tape

theorem drawSourceWithOracle_value (oracle : Oracle) (source tape : Bits) :
    (drawSourceWithOracle oracle source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ (cutsWithOracle_value oracle)

def sourceBudget (length : ℕ) : ℕ :=
  2*MeasuredFallbackIndexedConstruction.sourceBudget length+controlBudget length

theorem budget_le {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    budget A w source.length ≤ sourceBudget source.length := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have sizing := Nat.mul_le_mul_left 2 (MeasuredFallbackIndexedConstruction.budget_le decoded)
  exact Nat.add_le_add sizing (Nat.add_le_add
    (MeasuredFactorBisectionControl.searchBudget_mono dim) (AddressedBisectionScheduler.searchBudget_mono dim))

theorem drawSourceWithOracle_paid (oracle : Oracle) (source tape : Bits) : (drawSourceWithOracle oracle source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSourceWithOracle,MeasuredGuardedAlignedDraw.drawSourceWithWork,
      MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_none]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    have paid := MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid (fallback oracle) (tape := tape) decoded
      (cutsWithOracle_paid oracle A w (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))
    exact paid.trans (budget_le decoded)

theorem drawSourceWithOracle_total_paid (oracle : Oracle) (source tape : Bits) :
    let result := drawSourceWithOracle oracle source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSourceWithOracle_value oracle source tape] at charged
  exact Nat.add_le_add charged (drawSourceWithOracle_paid oracle source tape)

abbrev ordinary := @ordinaryWithOracle reconstructing
abbrev ordinary_value := @ordinaryWithOracle_value reconstructing
abbrev ordinary_paid := @ordinaryWithOracle_paid reconstructing

abbrev processed := @processedWithOracle reconstructing
abbrev processed_value := @processedWithOracle_value reconstructing
abbrev processed_paid := @processedWithOracle_paid reconstructing

abbrev cuts := @cutsWithOracle reconstructing
abbrev cuts_value := @cutsWithOracle_value reconstructing
abbrev cuts_paid := @cutsWithOracle_paid reconstructing

abbrev drawSource := drawSourceWithOracle reconstructing
abbrev drawSource_value := drawSourceWithOracle_value reconstructing
abbrev drawSource_paid := drawSourceWithOracle_paid reconstructing
abbrev drawSource_total_paid := drawSourceWithOracle_total_paid reconstructing

abbrev drawSourceDecision := drawSourceWithOracle decisionOnly
abbrev drawSourceDecision_value := drawSourceWithOracle_value decisionOnly
abbrev drawSourceDecision_paid := drawSourceWithOracle_paid decisionOnly
abbrev drawSourceDecision_total_paid := drawSourceWithOracle_total_paid decisionOnly

end DirectedFlowCutGap.MeasuredFallbackRawFactorConstruction
