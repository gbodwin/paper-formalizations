import DirectedFlowCutGap.MachineGraphFactorFallbackWork
import DirectedFlowCutGap.MachineFactorSearchEngine
import DirectedFlowCutGap.MachineAddressedFactorTrial

/-! Instantiate the original graph fallback with addressed bisection,
stored row arithmetic, projection arithmetic, rational normalization and the terminal sign check. -/
namespace DirectedFlowCutGap.MachineAddressedTrialGraphFallback

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFallbackFactorSearch (Result)

def engine : MachineGraphFactorSearch.Engine := MachineFactorSearchEngine.ofOracle {
  trial := MachineAddressedFactorTrial.trial
  budget := MachineAddressedFactorTrial.budget
  value := MachineAddressedFactorTrial.trial_value
  paid := MachineAddressedFactorTrial.trial_paid
}

def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  MachineGraphFactorSearch.runWithEngine engine A w

theorem evaluate_shape {n : ℕ} (A : Adjacency n) (w : Weights n) :
    ((evaluate A w).factor,(evaluate A w).calls) =
      ((MeasuredFallbackFactorSearch.runWithBinarySearch A w).factor,
        (MeasuredFallbackFactorSearch.runWithBinarySearch A w).calls) :=
  MachineGraphFactorSearch.runWithEngine_shape engine A w

theorem evaluate_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (evaluate A w).factor = RationalInstanceEdgeFactor.least A w :=
  MachineGraphFactorSearch.runWithEngine_exact engine A w

def evaluateSource (source : Bits) : Option Result :=
  (MeasuredRescaleWire.unpack source).map fun ⟨_,A,w⟩ => evaluate A w

theorem evaluateSource_exact {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    ∃ reached, evaluateSource source = some reached ∧ reached.factor = RationalInstanceEdgeFactor.least A w :=
  ⟨evaluate A w, by simp only [evaluateSource,parsed,Option.map_some],evaluate_exact A w⟩

def drawSource (source tape : Bits) :=
  MachineGraphFactorFallback.drawSourceUsing engine source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MachineGraphFactorFallback.drawSourceUsing_value engine source tape

theorem drawSource_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+
        MachineGraphFactorFallbackWork.sourceBudgetUsing engine source :=
  MachineGraphFactorFallbackWork.drawSourceUsing_total_paid engine source tape

end DirectedFlowCutGap.MachineAddressedTrialGraphFallback
