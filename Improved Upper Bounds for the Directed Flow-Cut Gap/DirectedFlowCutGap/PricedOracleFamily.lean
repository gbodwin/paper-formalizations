import DirectedFlowCutGap.RationalOriginalEdgeFamily
import DirectedFlowCutGap.StoredOracleBudget

/-! Connect the stored priced-cut interface to the original-weight family.
The oracle contract and its per-query ledger bound are separate hypotheses. -/
namespace DirectedFlowCutGap.PricedOracleFamily

open scoped NNRat BigOperators
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalOriginalEdgeFamily (buildUsing buildUsing_spec horizon light lightMass scale)
open StoredPriceOracleHistory (RecordedOracle raiseWith)

/-- The stored implementation produces the entire logical history, including
the ordered cuts, for the supplied oracle's own tie choices. -/
theorem history_value {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : Nat)
    (cutoff rate step : Fraction) (oracle : RecordedOracle (n * n))
    (select : (Edge n → ℚ≥0) → Finset (Edge n))
    (agrees : ∀ prices, (oracle prices).1.1 =
      BinaryLightCorridorHistory.indexedOracle finProdFinEquiv select
        (fun i => (decode prices[i.val]).value))
    (cutoffValue : (decode cutoff).value = RationalOriginalEdgeFamily.floor k α)
    (rateValue : (decode rate).value = 2 * α) (stepValue : (decode step).value = scale k) :
    (raiseWith A w (horizon A w α k) cutoff rate step oracle).1.1.1 =
      buildUsing A w α k select := by
  rw [StoredPriceOracleHistory.raiseWith_refines A w (horizon A w α k) cutoff rate step oracle
    select agrees, cutoffValue, rateValue, stepValue]
  rfl

/-- For any compliant priced-cut oracle, the stored history obeys the original
marginal bounds and adds at most one budgeted oracle call per round. -/
theorem history_spec_and_paid {n k width : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0)
    (hk : 0 < k) (hα : 0 < α) (small : lightMass A w α k ≤ 1 / 4)
    (factor : HasEdgeRoundingFactor (graph A) (weights w) (α : ℝ))
    (cutoff rate step : Fraction) (oracle : RecordedOracle (n * n))
    (select : (Edge n → ℚ≥0) → Finset (Edge n))
    (correct : ∀ c, (Good A w (select c) ∧ Disjoint (select c) (light A w α k)) ∧
      (∑ e ∈ select c, c e) ≤ (2 * α) * ∑ e, c e *
        max (RationalOriginalEdgeFamily.floor k α) (originalWeight A w e))
    (agrees : ∀ prices, (oracle prices).1.1 =
      BinaryLightCorridorHistory.indexedOracle finProdFinEquiv select
        (fun i => (decode prices[i.val]).value))
    (cutoffValue : (decode cutoff).value = RationalOriginalEdgeFamily.floor k α)
    (rateValue : (decode rate).value = 2 * α) (stepValue : (decode step).value = scale k)
    (positive : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (cutoffFit : StoredBounded cutoff width) (rateFit : StoredBounded rate width)
    (stepFit : StoredBounded step width) (cap : Nat)
    (paid : ∀ prices, (∀ i : Fin (n * n), StoredBounded prices[i.val]
      (BinaryLightPriceHistory.priceWidth (horizon A w α k) (3 * width + 5))) →
      (oracle prices).1.2.priceUnits + (oracle prices).2 ≤ cap) :
    let rounds := horizon A w α k
    let result := raiseWith A w rounds cutoff rate step oracle
    let cuts := result.1.1.1.cuts
    ((∀ X ∈ cuts, Good A w X ∧ Disjoint X (light A w α k)) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (α : ℝ)) ∧
    result.1.1.2 + result.1.2.priceUnits + result.2 ≤
      BinaryLightCorridorHistory.raisedPriceBudget n rounds width + rounds * cap := by
  have equality := history_value A w α k cutoff rate step oracle select agrees cutoffValue rateValue stepValue
  refine ⟨?_, StoredOracleBudget.raiseWith_recorded_paid A w (horizon A w α k) cutoff rate step oracle
    (BinaryLightCorridorHistory.indexedOracle finProdFinEquiv select) agrees positive fits cutoffFit rateFit
    stepFit cap paid⟩
  change let cuts := (raiseWith A w (horizon A w α k) cutoff rate step oracle).1.1.1.cuts
    (∀ X ∈ cuts, Good A w X ∧ Disjoint X (light A w α k)) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (α : ℝ)
  rw [equality]
  exact buildUsing_spec A w α hk hα small factor select correct

end DirectedFlowCutGap.PricedOracleFamily
