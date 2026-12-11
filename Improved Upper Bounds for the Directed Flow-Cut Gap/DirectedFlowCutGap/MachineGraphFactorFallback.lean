import DirectedFlowCutGap.MachineGraphFactorSearch
import DirectedFlowCutGap.MeasuredFallbackIndexedConstruction

/-! Run the original literal fallback with the graph-derived addressed
factor search in both the ordinary and processed branches. -/
namespace DirectedFlowCutGap.MachineGraphFactorFallback

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackIndexedConstruction (ordinaryWithFactor processedWithFactor)
open MeasuredFallbackFactorSearch (runWithIndexedCoordinates)
open MachineGraphFactorSearch (Engine terminal)

theorem factor_matches_indexed (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (MachineGraphFactorSearch.runWithEngine engine A w).factor = (runWithIndexedCoordinates A w).factor :=
  (congrArg Prod.fst (MachineGraphFactorSearch.runWithEngine_shape engine A w)).trans
    (congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithBinarySearch_shape A w))

def ordinaryUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (MachineGraphFactorSearch.runWithEngine engine A w)

theorem ordinaryUsing_value (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinaryUsing engine A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.ordinary_value]
  simp only [ordinaryUsing,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,factor_matches_indexed engine]

def processedUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (MachineGraphFactorSearch.runWithEngineFlags engine A)

theorem processedUsing_value (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processedUsing engine A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((MachineGraphFactorSearch.runWithEngine engine A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithIndexedCoordinates A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_matches_indexed engine]

def cutsUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processedUsing engine A w) (fun _ => ordinaryUsing engine A w)

theorem cutsUsing_value (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (cutsUsing engine A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl)
    (processedUsing_value engine A w) (ordinaryUsing_value engine A w)

def fallbackUsing (engine : Engine) : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w =>
    let result := cutsUsing engine A w
    (result.cuts,result.recorded)

def drawSourceUsing (engine : Engine) (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork (fallbackUsing engine) source tape

theorem drawSourceUsing_value (engine : Engine) (source tape : Bits) :
    (drawSourceUsing engine source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ (cutsUsing_value engine)

abbrev ordinary {n : ℕ} (A : Adjacency n) (w : Weights n) := ordinaryUsing terminal A w
abbrev processed {n : ℕ} (A : Adjacency n) (w : Weights n) := processedUsing terminal A w
abbrev cuts {n : ℕ} (A : Adjacency n) (w : Weights n) := cutsUsing terminal A w
abbrev drawSource (source tape : Bits) := drawSourceUsing terminal source tape

theorem ordinary_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := ordinaryUsing_value terminal A w

theorem processed_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := processedUsing_value terminal A w

theorem cuts_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w := cutsUsing_value terminal A w

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  drawSourceUsing_value terminal source tape

end DirectedFlowCutGap.MachineGraphFactorFallback
