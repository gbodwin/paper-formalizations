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

private theorem factor_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (MachineGraphFactorSearch.run A w).factor = (runWithIndexedCoordinates A w).factor :=
  (congrArg Prod.fst (MachineGraphFactorSearch.run_shape A w)).trans
    (congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithBinarySearch_shape A w))

def ordinary {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (MachineGraphFactorSearch.run A w)

theorem ordinary_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.ordinary_value]
  simp only [ordinary,MeasuredFallbackIndexedConstruction.ordinary,ordinaryWithFactor,factor_value]

def processed {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (MachineGraphFactorSearch.runWithFlags A)

theorem processed_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackIndexedConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((MachineGraphFactorSearch.run A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithIndexedCoordinates A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_value]

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processed A w) (fun _ => ordinary A w)

theorem cuts_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl)
    (processed_value A w) (ordinary_value A w)

private def fallback : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w =>
    let result := cuts A w
    (result.cuts,result.recorded)

def drawSource (source tape : Bits) := MeasuredGuardedAlignedDraw.drawSourceWithWork fallback source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

end DirectedFlowCutGap.MachineGraphFactorFallback
