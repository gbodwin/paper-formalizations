import DirectedFlowCutGap.CheckedTwoSidePricedFamily
import DirectedFlowCutGap.StoredCorridorScore
import DirectedFlowCutGap.PricedOracleFamily

/-! Use the binary minimum on a retained list of eligible level cuts. -/
namespace DirectedFlowCutGap.MeasuredCheckedLevelPrices

open scoped NNRat NNReal BigOperators
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalRows (Row get)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open BinaryCutPriceSelection (Choice minimum)
open RationalExactEdgeOracle (Edge)
open StoredCorridorScore (price score score_value scoreBound score_bounds)
open StoredPriceOracleHistory (RecordedOracle raiseWith)
open RationalOriginalEdgeFamily (floor light horizon buildUsing scale)
open RationalCheckedTwoSideOracle (CheckedLevels)

private def fee {n : Nat} (costs : Row (n * n)) (X : Finset (Edge n)) : ℚ≥0 :=
  ∑ e ∈ X, (decode (price costs e)).value

private def nonemptySamples {n : Nat} (first : Finset (Edge n)) (tail : List (Finset (Edge n)))
    (i : Fin (tail.length + 1)) : Finset (Edge n) := (first :: tail)[i.val]

private theorem nonemptySamples_tail {n : Nat} (first second : Finset (Edge n))
    (tail : List (Finset (Edge n))) :
    Fin.tail (nonemptySamples first (second :: tail)) = nonemptySamples second tail := by
  funext i
  rfl

private theorem binaryMinimum_value {n : Nat} (costs : Row (n * n))
    (first : Finset (Edge n)) (tail : List (Finset (Edge n))) :
    let chosen := minimum (score costs) tail.length (nonemptySamples first tail)
    chosen.value = (first :: tail).minOn (fee costs) (by simp) ∧
      (decode chosen.price).value = fee costs chosen.value := by
  induction tail generalizing first with
  | nil => exact ⟨rfl, score_value costs first⟩
  | cons second rest ih =>
    let tailChosen := minimum (score costs) rest.length (nonemptySamples second rest)
    have sampleZero : nonemptySamples first (second :: rest) 0 = first := rfl
    obtain ⟨pick, amount⟩ := ih second
    change tailChosen.value = _ at pick
    change (decode tailChosen.price).value = fee costs tailChosen.value at amount
    let tailPrice := (minimum (score costs) rest.length (nonemptySamples second rest)).price
    have compares : (BinaryRational.le (score costs first).1 tailPrice).1 = true ↔
        fee costs first ≤ fee costs tailChosen.value := by
      change (BinaryRational.le (score costs first).1 tailChosen.price).1 = true ↔ _
      rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, score_value, amount]
      rfl
    simp only [List.length_cons, minimum, sampleZero, nonemptySamples_tail, List.minOn_cons, List.cons_ne_nil,
      dite_false, ← pick]
    by_cases smaller : fee costs first ≤ fee costs tailChosen.value
    · have earlier := compares.mpr smaller
      dsimp only [tailPrice] at earlier
      rw [ite_eq_left earlier]
      simp only [minOn, smaller, ite_true]
      exact ⟨True.intro, score_value costs first⟩
    · have later : (BinaryRational.le (score costs first).1 tailPrice).1 ≠ true :=
        fun h => smaller (compares.mp h)
      dsimp only [tailPrice] at later
      rw [ite_eq_right later]
      simp only [minOn, ite_eq_right smaller]
      exact ⟨rfl, amount⟩

private def scanMinimum {n : Nat} (costs : Row (n * n)) :
    Finset (Edge n) → List (Finset (Edge n)) → Choice (Finset (Edge n))
  | first, [] =>
    let amount := score costs first
    ⟨first, amount.1, amount.2⟩
  | first, second :: tail =>
    let head := score costs first
    let rest := scanMinimum costs second tail
    let compared := BinaryRational.le head.1 rest.price
    let work := head.2 + rest.charge + compared.2
    if compared.1 then ⟨first, head.1, work⟩ else ⟨rest.value, rest.price, work⟩

private theorem scanMinimum_eq {n : Nat} (costs : Row (n * n)) (first : Finset (Edge n))
    (tail : List (Finset (Edge n))) :
    scanMinimum costs first tail = minimum (score costs) tail.length (nonemptySamples first tail) := by
  induction tail generalizing first with
  | nil => rfl
  | cons second tail ih =>
    simp only [scanMinimum, ih, List.length_cons, minimum, nonemptySamples_tail]
    rfl

def minimumOn {n : Nat} (costs : Row (n * n)) : List (Finset (Edge n)) → Option (Choice (Finset (Edge n)))
  | [] => none
  | first :: tail => some (scanMinimum costs first tail)

theorem minimumOn_cons {n : Nat} (costs : Row (n * n)) (first : Finset (Edge n)) (tail : List (Finset (Edge n))) :
    minimumOn costs (first :: tail) =
      some (minimum (score costs) tail.length (fun i : Fin (tail.length + 1) => (first :: tail)[i.val])) :=
  congrArg some (scanMinimum_eq costs first tail)

theorem minimumOn_value {n : Nat} (costs : Row (n * n)) (eligible : List (Finset (Edge n))) :
    (minimumOn costs eligible).map Choice.value = eligible.minOn? (fee costs) := by
  cases eligible with
  | nil => rfl
  | cons first rest =>
    simp only [minimumOn, scanMinimum_eq, Option.map_some]
    rw [List.minOn?_eq_some_minOn (by simp)]
    exact congrArg some (binaryMinimum_value costs first rest).1

def queryBudget (n width count : Nat) : Nat :=
  count * (scoreBound n width + 2048 * (n * n * (width + 1) + 2)^2 + 1) + n * n + 4

/-- The caller supplies the already checked and light-filtered cut inventory. -/
def recorded {n : Nat} (eligible : List (Finset (Edge n))) : RecordedOracle (n * n) := fun costs =>
  let chosen := minimumOn costs eligible
  let X := (chosen.map Choice.value).getD ∅
  let charge := (chosen.map Choice.charge).getD 0
  ((X.map finProdFinEquiv.toEmbedding,
    ⟨charge + eligible.length + X.card + 4, eligible.length, 0, eligible.length⟩), 0)

theorem recorded_value {n : Nat} (entry : RationalCheckedTwoSideOracle.CheckedLevels n)
    (avoid : Finset (Edge n)) (costs : Row (n * n)) :
    let eligible := entry.cuts.filter (fun X => decide (Disjoint X avoid))
    ((recorded eligible costs).1).1 = BinaryLightCorridorHistory.indexedOracle finProdFinEquiv
      (CheckedTwoSidePricedFamily.select entry avoid) (fun i => (decode costs[i.val]).value) := by
  simp only [recorded, minimumOn_value, BinaryLightCorridorHistory.indexedOracle,
    CheckedTwoSidePricedFamily.select]
  rfl

theorem recorded_paid {n width : Nat} (eligible : List (Finset (Edge n))) (costs : Row (n * n))
    (positive : 1 ≤ width) (fits : ∀ i : Fin (n * n), StoredBounded (get costs i) width) :
    (recorded eligible costs).1.2.priceUnits + (recorded eligible costs).2 ≤ queryBudget n width eligible.length := by
  have cardBound (X : Finset (Edge n)) : X.card ≤ n * n := by
    simpa using Finset.card_le_univ X
  cases eligible with
  | nil => simp [recorded, minimumOn, queryBudget]
  | cons first tail =>
    let samples := nonemptySamples first tail
    let chosen := minimum (score costs) tail.length samples
    let compare := 2048 * (n * n * (width + 1) + 2)^2
    have paid := (BinaryCutPriceSelection.minimum_charge (score costs) tail.length samples
      (n * n * (width + 1) + 1) (scoreBound n width)
      (fun i => score_bounds costs (samples i) positive fits)).2
    have cost := cardBound chosen.value
    change chosen.charge ≤ (tail.length + 1) * scoreBound n width + tail.length * compare at paid
    simp only [recorded, minimumOn, scanMinimum_eq, Option.map_some, Option.getD_some, Nat.add_zero]
    change chosen.charge + (tail.length + 1) + chosen.value.card + 4 ≤
      (tail.length + 1) * (scoreBound n width + compare + 1) + n * n + 4
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have comparisons : tail.length * compare ≤ (tail.length + 1) * compare :=
      Nat.mul_le_mul_right compare (Nat.le_succ tail.length)
    omega

def eligibleCuts {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n) :
    List (Finset (Edge n)) :=
  entry.cuts.filter (fun X => decide (Disjoint X (light A w 1 k)))

/-- The eligible inventory is retained across every price query in the history.
The oracle ledger accounts for sequential visits, score sums, binary
comparisons, and the number of mapped coordinates. -/
def history {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n)
    (cutoff rate step : Fraction) :=
  raiseWith A w (horizon A w 1 k) cutoff rate step (recorded (eligibleCuts A w k entry))

theorem history_value {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n)
    (cutoff rate step : Fraction)
    (cutoffValue : (decode cutoff).value = floor k 1)
    (rateValue : (decode rate).value = 2) (stepValue : (decode step).value = scale k) :
    (history A w k entry cutoff rate step).1.1.1 =
      buildUsing A w 1 k (CheckedTwoSidePricedFamily.select entry (light A w 1 k)) :=
  PricedOracleFamily.history_value A w 1 k cutoff rate step _ _
    (recorded_value entry (light A w 1 k)) cutoffValue (by simpa only [mul_one] using rateValue) stepValue

theorem history_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n)
    (cutoff rate step : Fraction) (positive : 1 ≤ width)
    (weightsFit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (cutoffFit : StoredBounded cutoff width) (rateFit : StoredBounded rate width)
    (stepFit : StoredBounded step width) :
    let rounds := horizon A w 1 k
    let reachedWidth := BinaryLightPriceHistory.priceWidth rounds (3 * width + 5)
    let result := history A w k entry cutoff rate step
    result.1.1.2 + result.1.2.priceUnits + result.2 ≤
      BinaryLightCorridorHistory.raisedPriceBudget n rounds width +
        rounds * queryBudget n reachedWidth (eligibleCuts A w k entry).length := by
  let eligible := eligibleCuts A w k entry
  let select := CheckedTwoSidePricedFamily.select entry (light A w 1 k)
  let rounds := horizon A w 1 k
  let reachedWidth := BinaryLightPriceHistory.priceWidth rounds (3 * width + 5)
  have reachedPositive : 1 ≤ reachedWidth := by
    simp [reachedWidth, BinaryLightPriceHistory.priceWidth]
  exact StoredOracleBudget.raiseWith_recorded_paid A w rounds cutoff rate step (recorded eligible)
    (BinaryLightCorridorHistory.indexedOracle finProdFinEquiv select)
    (recorded_value entry (light A w 1 k)) positive weightsFit cutoffFit rateFit stepFit
    (queryBudget n reachedWidth eligible.length) (fun costs fits => recorded_paid eligible costs reachedPositive fits)

end DirectedFlowCutGap.MeasuredCheckedLevelPrices
