import DirectedFlowCutGap.StoredCorridorMaskedHistory
import DirectedFlowCutGap.StoredCorridorMaskedSelected

namespace DirectedFlowCutGap.StoredCorridorFlaggedHistory

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction decode)
open RationalEdgeThresholds (Weights)
open RationalOriginalEdgeFamily (light)
open StoredCorridorCutMask (toCut)

/-- Build forbidden flags once and keep the resulting history in mask form. -/
def build {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction) : StoredCorridorMaskedHistory.BuiltMasks n :=
  StoredCorridorMaskedHistory.buildMasks A w k factor cutoff rate step
    (StoredCorridorMaskedOracle.prepareFlagged A w cutoff)

theorem history_eq {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction)
    (cutoffExact : (decode cutoff).value = RationalOriginalEdgeFamily.floor k (factor : ℚ≥0)) :
    (build A w k factor cutoff rate step).history =
      (StoredCorridorMaskedHistory.buildMasks A w k factor cutoff rate step
        (StoredCorridorMaskedOracle.prepare A w (light A w factor k))).history := by
  simp only [build, StoredCorridorMaskedHistory.buildMasks,
    StoredCorridorMaskedOracle.prepareFlagged_eq A w cutoff factor k cutoffExact]

theorem cuts_eq {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction)
    (cutoffExact : (decode cutoff).value = RationalOriginalEdgeFamily.floor k (factor : ℚ≥0)) :
    (build A w k factor cutoff rate step).history.cuts.map toCut =
      (StoredCorridorMaskedHistory.build A w k factor cutoff rate step).history.cuts := by
  simp only [history_eq A w k factor cutoff rate step cutoffExact, StoredCorridorMaskedHistory.build]

theorem draw_eq {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction)
    (cutoffExact : (decode cutoff).value = RationalOriginalEdgeFamily.floor k (factor : ℚ≥0))
    (trials : ℕ) (tape : Bits) :
    StoredCorridorMaskedSelected.drawMasks (build A w k factor cutoff rate step).history.cuts trials tape =
      EncodedSolverBits.run (BinaryFamilySampler.choose
        (StoredCorridorMaskedHistory.build A w k factor cutoff rate step).history.cuts trials) tape := by
  rw [StoredCorridorMaskedSelected.drawMasks_refines,
    cuts_eq A w k factor cutoff rate step cutoffExact]

end DirectedFlowCutGap.StoredCorridorFlaggedHistory
