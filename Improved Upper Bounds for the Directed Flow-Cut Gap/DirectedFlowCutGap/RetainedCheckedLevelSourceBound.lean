import DirectedFlowCutGap.RationalHorizonSourceBudget
import DirectedFlowCutGap.RetainedCheckedLevelPrices

/-! Give the retained metered history a source-length upper bound when the
original graph parses and the level certificate has already been checked. -/
namespace DirectedFlowCutGap.RetainedCheckedLevelSourceBound

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge arcSet)
open RationalOriginalEdgeFamily (horizon)
open RationalCheckedTwoSideOracle (CheckedLevels prepareChecked prepareChecked_fields)
open RetainedCheckedLevelPrices (history history_paid packBudget queryBudget scoreBudget)
open MeasuredCheckedLevelPrices (eligibleCuts)
open BinaryLightPriceHistory (priceWidth)
open BinaryLightCorridorHistory (raisedPriceBudget)

def budget (length width : Nat) : Nat :=
  let rounds := RationalHorizonSourceBudget.budget length
  let count := 2 * length * length + 3
  raisedPriceBudget length rounds width + rounds * queryBudget length
    (priceWidth rounds (3 * width + 5)) count + count * (packBudget length + 4) + 1

theorem source_paid {source : Bits} {n k width : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (vertices : 0 < n) (scaleFit : k ≤ source.length * source.length)
    (side : Edge n → Bool) (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry)
    (cutoff rate step : Fraction) (positive : 1 ≤ width)
    (weightsFit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (cutoffFit : StoredBounded cutoff width) (rateFit : StoredBounded rate width)
    (stepFit : StoredBounded step width) :
    let result := history A w k entry cutoff rate step
    result.1.1.1.2 + result.1.1.2.priceUnits + result.1.2 + result.2 ≤ budget source.length width := by
  let length := source.length
  let rounds := horizon A w 1 k
  let count := (eligibleCuts A w k entry).length
  have dim : n ≤ length := (MeasuredRescaleWire.unpack_fields decoded).1
  have roundsFit : rounds ≤ RationalHorizonSourceBudget.budget length := by
    simpa only [Nat.cast_one] using RationalHorizonSourceBudget.horizon_le_source_budget_at_scale
      decoded (α := 1) vertices scaleFit
  have arcsFit : (arcSet A).card ≤ length * length := by
    have localBound : (arcSet A).card ≤ n * n := by simpa [Edge] using Finset.card_le_univ (arcSet A)
    exact localBound.trans (Nat.mul_le_mul dim dim)
  have size : entry.cuts.length = 2 * (arcSet A).card + 3 := by
    rw [(prepareChecked_fields A w side entry accepted).1, List.length_map, RationalTwoSideOracle.levels_length]
  have countFit : count ≤ 2 * length * length + 3 := by
    refine (List.length_filter_le ..).trans ?_
    rw [size, Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 arcsFit) 3
  have paid := history_paid A w k entry cutoff rate step positive weightsFit cutoffFit rateFit stepFit
  apply paid.trans
  change raisedPriceBudget n rounds width + rounds * queryBudget n
    (priceWidth rounds (3 * width + 5)) count + count * (packBudget n + 4) + 1 ≤ budget length width
  unfold budget raisedPriceBudget queryBudget scoreBudget packBudget priceWidth
    BinaryLightPriceHistory.prepareBound BinaryLightPriceHistory.updateBound
    EncodedRoundingInput.arrayBound BinaryFractionalRows.sumBound
  dsimp only
  gcongr

end DirectedFlowCutGap.RetainedCheckedLevelSourceBound
