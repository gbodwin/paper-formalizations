import DirectedFlowCutGap.RationalPositiveSupportSearch
import DirectedFlowCutGap.RationalClippedThresholdComplete

/-! A successfully decoded graph can use a checked positive-support
path condition to enter the existing clipped construction. -/
namespace DirectedFlowCutGap.RationalPositiveSupportWire

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open RationalQuadraticCorridorWire (Outcome)

def check {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier span : ℕ) : Bool :=
  let W := originalTotal A w
  decide (2 ≤ n ∧ 0 < multiplier ∧ 0 < span ∧ 1 ≤ W ∧
    W * (span : ℚ≥0) + 2 * (a : ℚ≥0) * (multiplier : ℚ≥0) ≤
      2 * (a : ℚ≥0) * ((a : ℚ≥0) * (multiplier : ℚ≥0))) &&
    RationalPositiveSupportSearch.check (corridorAdjacency A w a) w
      (RationalTunableEdgeFamily.processed (a * multiplier) w) span

theorem clipped_of_check {source : Bits} {n a multiplier span : ℕ}
    (A : Adjacency n) (w : Weights n)
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (factor : a = RationalUniversalEdgeFactor.compute n (originalTotal A w))
    (passed : check A w a multiplier span = true) :
    RationalQuadraticCorridorWire.runClipped source multiplier =
      some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at passed
  obtain ⟨⟨vertices,positive,spanPos,unit,rawBudget⟩,search⟩ := passed
  have realBudget : (originalTotal A w : ℝ) * (span : ℝ) + 2 * (a : ℝ) * (multiplier : ℝ) ≤
      2 * (a : ℝ) * ((a : ℝ) * (multiplier : ℝ)) := by
    exact_mod_cast rawBudget
  have budget : (originalTotal A w : ℝ) * (span : ℝ) ≤
      2 * ((a : ℝ) - 1) * ((a : ℝ) * (multiplier : ℝ)) := by
    linarith
  obtain ⟨s,t,demand,p,shortEnough⟩ := (RationalPositiveSupportSearch.check_iff _ _ _ _).mp search
  rw [RationalTunableEdgeFamily.processed_value] at shortEnough
  exact RationalQuadraticCorridorWire.runClipped_of_positive_path A w parsed vertices positive
    spanPos unit factor budget demand p shortEnough

def run (source : Bits) (multiplier span : ℕ) : Option Outcome := do
  let ⟨n,(A,w)⟩ ← MeasuredRescaleWire.unpack source
  let a := RationalUniversalEdgeFactor.compute n (originalTotal A w)
  if check A w a multiplier span then
    some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩
  else none

theorem run_agrees {source : Bits} {multiplier span : ℕ} {value : Outcome}
    (output : run source multiplier span = some value) :
    RationalQuadraticCorridorWire.runClipped source multiplier = some value := by
  cases parsed : MeasuredRescaleWire.unpack source with
  | none => simp [run,parsed] at output
  | some fields =>
    obtain ⟨n,A,w⟩ := fields
    let a := RationalUniversalEdgeFactor.compute n (originalTotal A w)
    by_cases accepted : check A w a multiplier span = true
    · have canonical := clipped_of_check A w parsed (a := a) rfl accepted
      have same : some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩ = some value := by
        simpa [run,parsed,a,accepted] using output
      exact canonical.trans same
    · simp [run,parsed,a,accepted] at output

end DirectedFlowCutGap.RationalPositiveSupportWire
