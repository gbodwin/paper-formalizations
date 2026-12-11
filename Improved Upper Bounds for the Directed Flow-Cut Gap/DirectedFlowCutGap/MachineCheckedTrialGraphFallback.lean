import DirectedFlowCutGap.MachineAddressedFactorTrial
import DirectedFlowCutGap.MachineTrialAccess
import DirectedFlowCutGap.MachineFactorSearchEngine
import DirectedFlowCutGap.MachineGraphFactorFallbackWork

/-! Include checked weight and packed-mask reads in each reached factor
trial. Reuse the graph-independent scheduler with a source-width bound. -/
namespace DirectedFlowCutGap.MachineCheckedTrialGraphFallback

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open BinaryRational (StoredBounded)
open MeasuredFallbackFactorSearch (Result)
open MachineAddressedFactorTrial (trialWithAccess trialWithAccess_value trialWithAccess_paid accessBudget accessBudget_mono)

def trial {n m : ℕ} (graphWidth : ℕ) (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Bool × ℕ :=
  if n.size ≤ graphWidth then trialWithAccess (MachineTrialAccess.access A w) coordinates cuts word
  else MachineAddressedFactorTrial.trial A w coordinates cuts word

theorem trial_uses_checked {n m graphWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) (word : Bits) (fits : n.size ≤ graphWidth) :
    trial graphWidth A w coordinates cuts word = trialWithAccess (MachineTrialAccess.access A w) coordinates cuts word := by
  unfold trial
  split
  · rfl
  · contradiction

theorem trial_frame_uses_checked {source : Bits} {n m : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) (word : Bits) :
    trial source.length A w coordinates cuts word = trialWithAccess (MachineTrialAccess.access A w) coordinates cuts word :=
  trial_uses_checked A w coordinates cuts word
    ((BinaryNaturalOperations.size_le_self n).trans (MeasuredRescaleWire.unpack_fields parsed).1)

theorem trial_value {n m : ℕ} (graphWidth : ℕ) (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) :
    (trial graphWidth A w coordinates cuts word).1 = MachineTerminalFactorSearch.referenceDecision A w coordinates cuts (value word) := by
  unfold trial
  split
  · exact trialWithAccess_value (MachineTrialAccess.access A w) coordinates cuts word
  · exact MachineAddressedFactorTrial.trial_value A w coordinates cuts word

def budget (graphWidth coordinates cuts width : ℕ) : ℕ :=
  accessBudget coordinates cuts width (MachineTrialAccess.weightBudget graphWidth) (MachineRowMajorMaskRead.budget graphWidth)

theorem trial_paid {n m width indexWidth : ℕ} (graphWidth : ℕ) (A : Adjacency n) (w : Weights n)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) (word : Bits) (positive : 1 ≤ width)
    (wordFit : word.length ≤ width) (indexFit : m.size ≤ indexWidth)
    (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (trial graphWidth A w coordinates cuts word).2 ≤
      budget graphWidth m cuts.length width+MeasuredFallbackCoordinateReads.budget m indexWidth := by
  unfold trial
  split
  · rename_i fits
    have fee := trialWithAccess_paid (MachineTrialAccess.access A w) coordinates cuts word positive wordFit indexFit fields
    exact fee.trans (Nat.add_le_add_right (accessBudget_mono (MachineTrialAccess.weightBudget_mono fits)
      (MachineRowMajorMaskRead.budget_mono fits)) _)
  · have fee := MachineAddressedFactorTrial.trial_paid A w coordinates cuts word positive wordFit indexFit fields
    exact fee.trans (Nat.add_le_add_right (accessBudget_mono (MachineTrialAccess.recordedWeight_le graphWidth)
      (MachineTrialAccess.recordedFlag_le graphWidth)) _)

def engine (graphWidth : ℕ) : MachineGraphFactorSearch.Engine := MachineFactorSearchEngine.ofOracle {
  trial := trial graphWidth
  budget := budget graphWidth
  value := trial_value graphWidth
  paid := trial_paid graphWidth
}

def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  MachineGraphFactorSearch.runWithEngine (engine n.size) A w

theorem evaluate_shape {n : ℕ} (A : Adjacency n) (w : Weights n) :
    ((evaluate A w).factor,(evaluate A w).calls) =
      ((MeasuredFallbackFactorSearch.runWithBinarySearch A w).factor,
        (MeasuredFallbackFactorSearch.runWithBinarySearch A w).calls) :=
  MachineGraphFactorSearch.runWithEngine_shape (engine n.size) A w

theorem evaluate_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (evaluate A w).factor = RationalInstanceEdgeFactor.least A w :=
  MachineGraphFactorSearch.runWithEngine_exact (engine n.size) A w

def evaluateSource (source : Bits) : Option Result :=
  (MeasuredRescaleWire.unpack source).map fun ⟨_,A,w⟩ => evaluate A w

theorem evaluateSource_exact {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) :
    ∃ reached, evaluateSource source = some reached ∧ reached.factor = RationalInstanceEdgeFactor.least A w :=
  ⟨evaluate A w, by simp only [evaluateSource,parsed,Option.map_some],evaluate_exact A w⟩

def drawSource (source tape : Bits) :=
  MachineGraphFactorFallback.drawSourceUsing (engine source.length) source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MachineGraphFactorFallback.drawSourceUsing_value (engine source.length) source tape

theorem drawSource_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+
        MachineGraphFactorFallbackWork.sourceBudgetUsing (engine source.length) source :=
  MachineGraphFactorFallbackWork.drawSourceUsing_total_paid (engine source.length) source tape

end DirectedFlowCutGap.MachineCheckedTrialGraphFallback
