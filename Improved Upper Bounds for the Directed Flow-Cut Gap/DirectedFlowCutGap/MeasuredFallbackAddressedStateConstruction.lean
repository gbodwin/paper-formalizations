import DirectedFlowCutGap.MeasuredFallbackSearchConstruction
import DirectedFlowCutGap.AddressedBisectionScheduler

/-! Retain the physical endpoint state inside the exact typed factor and the
original ordinary and processed literal fallback constructions. -/
namespace DirectedFlowCutGap.MeasuredFallbackAddressedStateConstruction

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackFactorSearch (SearchControl runWithControl runWithIndexedCoordinates)

def control : SearchControl where
  search := AddressedBisectionScheduler.searchTotal
  budget := AddressedBisectionScheduler.searchBudget
  value := AddressedBisectionScheduler.searchTotal_value
  paid := AddressedBisectionScheduler.searchTotal_paid
  budget_mono := by
    intro _ _ h
    exact AddressedBisectionScheduler.searchBudget_mono h

def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : MeasuredFallbackFactorSearch.Result :=
  runWithControl control A w

theorem evaluate_factor {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (evaluate A w).factor = RationalInstanceEdgeFactor.least A w :=
  MeasuredFallbackFactorSearch.runWithControl_factor_exact control A w

theorem evaluate_trials {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let reached := evaluate A w
    let indexed := runWithIndexedCoordinates A w
    (reached.factor,reached.calls,reached.trialWork) = (indexed.factor,indexed.calls,indexed.trialWork) :=
  MeasuredFallbackFactorSearch.runWithControl_shape control A w

def ordinary {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackSearchConstruction.ordinary control A w

theorem ordinary_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts :=
  MeasuredFallbackSearchConstruction.ordinary_value control A w

def processed {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackSearchConstruction.processed control A w

theorem processed_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts :=
  MeasuredFallbackSearchConstruction.processed_value control A w

def drawSource (source tape : Bits) := MeasuredFallbackSearchConstruction.drawSource control source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredFallbackSearchConstruction.drawSource_value control source tape

def sourceBudget (length : ℕ) := MeasuredFallbackSearchConstruction.sourceBudget control length

theorem drawSource_paid (source tape : Bits) :
    (drawSource source tape).2 ≤ sourceBudget source.length :=
  MeasuredFallbackSearchConstruction.drawSource_paid control source tape

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length :=
  MeasuredFallbackSearchConstruction.drawSource_total_paid control source tape

end DirectedFlowCutGap.MeasuredFallbackAddressedStateConstruction
