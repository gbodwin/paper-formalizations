import DirectedFlowCutGap.OptimalPathClipping
import DirectedFlowCutGap.RationalAutomaticPositiveSupport
import DirectedFlowCutGap.RationalClippedThresholdComplete

/-! Check the span allowed by the optimized quadratic score, including
the unit-factor case. -/
namespace DirectedFlowCutGap.RationalOptimalPositiveSupport

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal)
open RationalQuadraticCorridorGuard
  (corridorAdjacency corridor_original_weight_le clippedGuard_of_rational_threshold)
open RationalQuadraticCorridorWire (Outcome)
open ExactFlowCutGap (optimalPathThreshold path_mass_affords_optimal_clipping)

def spanBound (W : ℚ≥0) (a multiplier : ℕ) : ℕ :=
  ⌊(((2*a-1 : ℕ) : ℚ≥0)^2 * (multiplier : ℚ≥0)) / (2*W)⌋₊

theorem spanBound_iff {W : ℚ≥0} (positive : 0 < W) (a multiplier span : ℕ) :
    span ≤ spanBound W a multiplier ↔
      2*W*(span : ℚ≥0) ≤ ((2*a-1 : ℕ) : ℚ≥0)^2 * (multiplier : ℚ≥0) := by
  unfold spanBound
  rw [Nat.le_floor_iff zero_le, le_div_iff₀ (show 0 < 2*W by positivity), mul_comm (span : ℚ≥0)]

def check {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ) : Bool :=
  let total := originalTotal A w
  let span := spanBound total a multiplier
  decide (2 ≤ n ∧ 0 < a ∧ 0 < multiplier ∧ 0 < span ∧ 1 ≤ total) &&
    RationalPositiveSupportSearch.check (corridorAdjacency A w a) w
      (RationalTunableEdgeFamily.processed (a * multiplier) w) span

theorem guard_of_check {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (passed : check A w a multiplier = true) :
    RationalQuadraticCorridorGuard.clippedGuard A w a multiplier = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at passed
  obtain ⟨⟨vertices,aPos,positive,spanPos,unit⟩,search⟩ := passed
  let span := spanBound (originalTotal A w) a multiplier
  have numerically := (spanBound_iff (zero_lt_one.trans_le unit) a multiplier span).mp le_rfl
  have budget : 2 * (totalEdgeWeight (graph A) (weights w) : ℝ) * (span : ℝ) ≤
      (2 * (a : ℝ) - 1)^2 * (multiplier : ℝ) := by
    have casted : 2 * (originalTotal A w : ℝ) * (span : ℝ) ≤
        ((2*a-1 : ℕ) : ℝ)^2 * (multiplier : ℝ) := by exact_mod_cast numerically
    have total : (originalTotal A w : ℝ) = (totalEdgeWeight (graph A) (weights w) : ℝ) :=
      congrArg ((↑) : ℝ≥0 → ℝ) (RationalTunableEdgeFamily.originalTotal_value A w)
    rw [total, Nat.cast_sub (by omega : 1 ≤ 2*a)] at casted
    push_cast at casted
    exact casted
  obtain ⟨s,t,demand,p,shortEnough⟩ :=
    (RationalPositiveSupportSearch.check_iff _ _ _ _).mp search
  rw [RationalTunableEdgeFamily.processed_value] at shortEnough
  have witness := path_mass_affords_optimal_clipping (by omega) aPos positive spanPos
    (graph (corridorAdjacency A w a)) (weights w) (corridor_original_weight_le A w)
    demand p shortEnough budget
  exact clippedGuard_of_rational_threshold aPos A w unit (optimalPathThreshold a span) witness

def run (source : Bits) (multiplier : ℕ) : Option Outcome := do
  let ⟨n,(A,w)⟩ ← MeasuredRescaleWire.unpack source
  let a := RationalUniversalEdgeFactor.compute n (originalTotal A w)
  if check A w a multiplier then
    some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩
  else none

theorem run_agrees {source : Bits} {multiplier : ℕ} {value : Outcome}
    (output : run source multiplier = some value) :
    RationalQuadraticCorridorWire.runClipped source multiplier = some value := by
  cases parsed : MeasuredRescaleWire.unpack source with
  | none => simp [run,parsed] at output
  | some fields =>
    obtain ⟨n,A,w⟩ := fields
    let a := RationalUniversalEdgeFactor.compute n (originalTotal A w)
    by_cases accepted : check A w a multiplier = true
    · have flags := accepted
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at flags
      obtain ⟨⟨vertices,_,positive,_,unit⟩,_⟩ := flags
      have canonical := RationalQuadraticCorridorWire.runClipped_of_accept parsed vertices positive unit
        (guard_of_check A w a multiplier accepted)
      have same : some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩ = some value := by
        simpa [run,parsed,a,accepted] using output
      exact canonical.trans same
    · simp [run,parsed,a,accepted] at output

end DirectedFlowCutGap.RationalOptimalPositiveSupport
