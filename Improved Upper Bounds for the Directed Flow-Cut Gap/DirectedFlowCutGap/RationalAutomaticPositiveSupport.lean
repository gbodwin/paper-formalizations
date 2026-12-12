import DirectedFlowCutGap.RationalPositiveSupportWire
import DirectedFlowCutGap.RationalUnitBudgetEdgeFamily

/-! Compute the largest support span permitted by the original numerical
budget. A single check at this span covers every smaller valid choice. -/
namespace DirectedFlowCutGap.RationalAutomaticPositiveSupport

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalQuadraticCorridorWire (Outcome)
open RationalPositiveSupportWire (check)

private def allowance (a multiplier : ℕ) : ℚ≥0 :=
  2 * ((a - 1 : ℕ) : ℚ≥0) * (a : ℚ≥0) * (multiplier : ℚ≥0)

def spanBound (W : ℚ≥0) (a multiplier : ℕ) : ℕ := ⌊allowance a multiplier / W⌋₊

private theorem allowance_add (a multiplier : ℕ) :
    allowance a multiplier + 2 * (a : ℚ≥0) * (multiplier : ℚ≥0) =
      2 * (a : ℚ≥0) * ((a : ℚ≥0) * (multiplier : ℚ≥0)) := by
  cases a with
  | zero => simp [allowance]
  | succ n =>
    simp only [allowance, Nat.succ_sub_one, Nat.cast_succ]
    ring

theorem spanBound_iff {W : ℚ≥0} (positive : 0 < W) (a multiplier span : ℕ) :
    span ≤ spanBound W a multiplier ↔
      W * (span : ℚ≥0) + 2 * (a : ℚ≥0) * (multiplier : ℚ≥0) ≤
        2 * (a : ℚ≥0) * ((a : ℚ≥0) * (multiplier : ℚ≥0)) := by
  unfold spanBound
  rw [Nat.le_floor_iff zero_le, le_div_iff₀ positive, ← allowance_add, add_le_add_iff_right, mul_comm W]

theorem check_at_spanBound {n : ℕ} (A : Adjacency n) (w : Weights n)
    (a multiplier span : ℕ) (passed : check A w a multiplier span = true) :
    check A w a multiplier (spanBound (originalTotal A w) a multiplier) = true := by
  simp only [RationalPositiveSupportWire.check, Bool.and_eq_true, decide_eq_true_eq] at passed ⊢
  obtain ⟨⟨vertices,positive,spanPos,unit,budget⟩,search⟩ := passed
  have weightPos : 0 < originalTotal A w := zero_lt_one.trans_le unit
  have spanLe := (spanBound_iff weightPos a multiplier span).mpr budget
  have limitBudget := (spanBound_iff weightPos a multiplier _).mp le_rfl
  refine ⟨⟨vertices,positive,spanPos.trans_le spanLe,unit,limitBudget⟩,?_⟩
  obtain ⟨s,t,demand,p,shortEnough⟩ :=
    (RationalPositiveSupportSearch.check_iff _ _ _ _).mp search
  exact (RationalPositiveSupportSearch.check_iff _ _ _ _).mpr
    ⟨s,t,demand,p,shortEnough.trans spanLe⟩

def run (source : Bits) (multiplier : ℕ) : Option Outcome := do
  let ⟨n,(A,w)⟩ ← MeasuredRescaleWire.unpack source
  let W := originalTotal A w
  let a := RationalUniversalEdgeFactor.compute n W
  if check A w a multiplier (spanBound W a multiplier) then
    some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩
  else none

theorem run_of_manual {source : Bits} {multiplier span : ℕ} {value : Outcome}
    (output : RationalPositiveSupportWire.run source multiplier span = some value) :
    run source multiplier = some value := by
  cases parsed : MeasuredRescaleWire.unpack source with
  | none => simp [RationalPositiveSupportWire.run,parsed] at output
  | some fields =>
    obtain ⟨n,A,w⟩ := fields
    let a := RationalUniversalEdgeFactor.compute n (originalTotal A w)
    by_cases accepted : check A w a multiplier span = true
    · have bound := check_at_spanBound A w a multiplier span accepted
      have same : some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩ = some value := by
        simpa [RationalPositiveSupportWire.run,parsed,a,accepted] using output
      simpa [run,parsed,a,bound] using same
    · simp [RationalPositiveSupportWire.run,parsed,a,accepted] at output

theorem run_agrees {source : Bits} {multiplier : ℕ} {value : Outcome}
    (output : run source multiplier = some value) :
    RationalQuadraticCorridorWire.runClipped source multiplier = some value := by
  cases parsed : MeasuredRescaleWire.unpack source with
  | none => simp [run,parsed] at output
  | some fields =>
    obtain ⟨n,A,w⟩ := fields
    let a := RationalUniversalEdgeFactor.compute n (originalTotal A w)
    have manual : RationalPositiveSupportWire.run source multiplier
        (spanBound (originalTotal A w) a multiplier) = some value := by
      simpa [run,RationalPositiveSupportWire.run,parsed,a] using output
    exact RationalPositiveSupportWire.run_agrees manual

end DirectedFlowCutGap.RationalAutomaticPositiveSupport
