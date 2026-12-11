import DirectedFlowCutGap.MeasuredCheckedLevelPrices
import DirectedFlowCutGap.SequentialBinaryMinimum
import DirectedFlowCutGap.SequentialMaskedPrice

/-! Materialize the eligible masks once, then scan stored price fields in
the same row order as the existing indexed price oracle. -/
namespace DirectedFlowCutGap.RetainedCheckedLevelPrices

open scoped NNRat
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalRows (Row get sumBound)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open BinaryCutPriceSelection (Choice minimum_charge)
open RationalExactEdgeOracle (Edge)
open EncodedRoundingInput (arrayBound tabulate tabulate_value tabulate_bound)
open StoredPriceOracleHistory (RecordedOracle raiseWith)
open RationalOriginalEdgeFamily (buildUsing floor horizon light scale)
open RationalCheckedTwoSideOracle (CheckedLevels)
open MeasuredCheckedLevelPrices (eligibleCuts)

structure Candidate (n : Nat) where
  cut : Finset (Edge n)
  flags : Vector Bool (n * n)
  exactFlags : flags = Vector.ofFn (fun i => decide (finProdFinEquiv.symm i ∈ cut))

def pack {n : Nat} (X : Finset (Edge n)) : Candidate n × Nat :=
  let bits := tabulate (fun i : Fin (n * n) => (decide (finProdFinEquiv.symm i ∈ X), 2))
  (⟨X, bits.1, tabulate_value _⟩, bits.2)

def packBudget (n : Nat) := 2 * n * n + arrayBound (n * n)

theorem pack_paid {n : Nat} (X : Finset (Edge n)) : (pack X).2 ≤ packBudget n := by
  simpa only [pack, packBudget, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    tabulate_bound (fun i : Fin (n * n) => (decide (finProdFinEquiv.symm i ∈ X), 2)) 2 (fun _ => le_rfl)

def prepare {n : Nat} : List (Finset (Edge n)) → List (Candidate n) × Nat
  | [] => ([], 1)
  | X :: rest =>
    let first := pack X
    let tail := prepare rest
    (first.1 :: tail.1, first.2 + tail.2 + 3)

theorem prepare_value {n : Nat} (eligible : List (Finset (Edge n))) :
    (prepare eligible).1.map Candidate.cut = eligible := by
  induction eligible with
  | nil => rfl
  | cons X rest ih => simp only [prepare, List.map_cons, ih]; rfl

theorem prepare_paid {n : Nat} (eligible : List (Finset (Edge n))) :
    (prepare eligible).2 ≤ eligible.length * (packBudget n + 3) + 1 := by
  induction eligible with
  | nil => simp [prepare]
  | cons X rest ih =>
    have first := pack_paid X
    simp only [prepare, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def score {n : Nat} (prices : Row (n * n)) (candidate : Candidate n) : Fraction × Nat :=
  SequentialMaskedPrice.score candidate.flags prices

private theorem score_value {n : Nat} (prices : Row (n * n)) (candidate : Candidate n) :
    (score prices candidate).1 = (StoredCorridorScore.score prices candidate.cut).1 := by
  rw [score, SequentialMaskedPrice.score_value, candidate.exactFlags]
  simp only [StoredCorridorScore.score, tabulate_value]

def scoreBudget (n width : Nat) : Nat := n * n * (8 * width + 7) + 1 + sumBound (n * n) width

private theorem score_paid {n width : Nat} (prices : Row (n * n)) (candidate : Candidate n)
    (positive : 1 ≤ width) (fits : ∀ i : Fin (n * n), StoredBounded (get prices i) width) :
    StoredBounded (score prices candidate).1 (n * n * (width + 1) + 1) ∧
    (score prices candidate).2 ≤ scoreBudget n width :=
  SequentialMaskedPrice.score_paid candidate.flags prices positive fits

def minimumOn {n : Nat} (prices : Row (n * n)) : List (Candidate n) → Option (Choice (Candidate n))
  | [] => none
  | first :: tail => some (SequentialBinaryMinimum.scan (score prices) first tail)

theorem minimumOn_value {n : Nat} (prices : Row (n * n)) (candidates : List (Candidate n)) :
    (minimumOn prices candidates).map (Candidate.cut ∘ Choice.value) =
      (MeasuredCheckedLevelPrices.minimumOn prices (candidates.map Candidate.cut)).map Choice.value := by
  cases candidates with
  | nil => rfl
  | cons first tail =>
    have picks := (SequentialBinaryMinimum.scan_map Candidate.cut (score prices)
      (StoredCorridorScore.score prices) (score_value prices) first tail).1
    have aligned := (SequentialBinaryMinimum.scan_eq (StoredCorridorScore.score prices)
      first.cut (tail.map Candidate.cut))
    simp only [minimumOn, Option.map_some, Function.comp_apply, List.map_cons, picks,
      MeasuredCheckedLevelPrices.minimumOn_cons]
    congr 1
    rw [aligned]
    rfl

def queryBudget (n width count : Nat) : Nat :=
  count * (scoreBudget n width + 2048 * (n * n * (width + 1) + 2)^2 + 1) + n * n + 4

private def recordedUsingCount {n : Nat} (candidates : List (Candidate n)) (count : Nat) :
    RecordedOracle (n * n) := fun prices =>
    let chosen := minimumOn prices candidates
    let cut := (chosen.map (Candidate.cut ∘ Choice.value)).getD ∅
    let work := (chosen.map Choice.charge).getD 0
    ((cut.map finProdFinEquiv.toEmbedding, ⟨work + count + cut.card + 4, count, 0, count⟩), 0)

def recorded {n : Nat} (candidates : List (Candidate n)) : RecordedOracle (n * n) :=
  recordedUsingCount candidates candidates.length

theorem recorded_value {n : Nat} (candidates : List (Candidate n)) (prices : Row (n * n)) :
    (recorded candidates prices).1.1 = (MeasuredCheckedLevelPrices.recorded (candidates.map Candidate.cut) prices).1.1 := by
  simp only [recorded, recordedUsingCount, MeasuredCheckedLevelPrices.recorded, minimumOn_value]

theorem recorded_paid {n width : Nat} (candidates : List (Candidate n)) (prices : Row (n * n))
    (positive : 1 ≤ width) (fits : ∀ i : Fin (n * n), StoredBounded (get prices i) width) :
    (recorded candidates prices).1.2.priceUnits ≤ queryBudget n width candidates.length := by
  have maxCard (X : Finset (Edge n)) : X.card ≤ n * n := by simpa using Finset.card_le_univ X
  cases candidates with
  | nil => simp [recorded, recordedUsingCount, minimumOn, queryBudget]
  | cons first rest =>
    let samples := SequentialBinaryMinimum.samples first rest
    let chosen := BinaryCutPriceSelection.minimum (score prices) rest.length samples
    let compare := 2048 * (n * n * (width + 1) + 2)^2
    have meter := (minimum_charge (score prices) rest.length samples
      (n * n * (width + 1) + 1) (scoreBudget n width) (fun i => score_paid prices (samples i) positive fits)).2
    change chosen.charge ≤ (rest.length + 1) * scoreBudget n width + rest.length * compare at meter
    have cap := maxCard chosen.value.cut
    have cmp : rest.length * compare ≤ (rest.length + 1) * compare :=
      Nat.mul_le_mul_right compare (Nat.le_succ rest.length)
    simp only [recorded, recordedUsingCount, minimumOn, SequentialBinaryMinimum.scan_eq, Option.map_some,
      Option.getD_some, Function.comp_apply]
    change chosen.charge + (rest.length + 1) + chosen.value.cut.card + 4 ≤
      (rest.length + 1) * (scoreBudget n width + compare + 1) + n * n + 4
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

def history {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n)
    (cutoff rate step : Fraction) :=
  let inventory := prepare (eligibleCuts A w k entry)
  let count := inventory.1.length
  (raiseWith A w (horizon A w 1 k) cutoff rate step (recordedUsingCount inventory.1 count),
    inventory.2 + count)

private theorem agrees {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n)
    (prices : Row (n * n)) :
    (recorded (prepare (eligibleCuts A w k entry)).1 prices).1.1 =
      BinaryLightCorridorHistory.indexedOracle finProdFinEquiv
        (CheckedTwoSidePricedFamily.select entry (light A w 1 k))
        (fun i => (decode prices[i.val]).value) := by
  rw [recorded_value, prepare_value]
  exact MeasuredCheckedLevelPrices.recorded_value entry (light A w 1 k) prices

theorem history_value {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n)
    (cutoff rate step : Fraction)
    (cutoffValue : (decode cutoff).value = floor k 1)
    (rateValue : (decode rate).value = 2) (stepValue : (decode step).value = scale k) :
    (history A w k entry cutoff rate step).1.1.1.1 =
      buildUsing A w 1 k (CheckedTwoSidePricedFamily.select entry (light A w 1 k)) :=
  PricedOracleFamily.history_value A w 1 k cutoff rate step _ _ (agrees A w k entry) cutoffValue
    (by simpa only [mul_one] using rateValue) stepValue

/-- Count one mask layout, then the reached price copies, arithmetic and
comparisons. Level construction and initial eligibility checks stay separate. -/
theorem history_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n)
    (cutoff rate step : Fraction) (positive : 1 ≤ width)
    (weightsFit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (cutoffFit : StoredBounded cutoff width) (rateFit : StoredBounded rate width)
    (stepFit : StoredBounded step width) :
    let rounds := horizon A w 1 k
    let reachedWidth := BinaryLightPriceHistory.priceWidth rounds (3 * width + 5)
    let count := (eligibleCuts A w k entry).length
    let result := history A w k entry cutoff rate step
    result.1.1.1.2 + result.1.1.2.priceUnits + result.1.2 + result.2 ≤
      BinaryLightCorridorHistory.raisedPriceBudget n rounds width +
        rounds * queryBudget n reachedWidth count + count * (packBudget n + 4) + 1 := by
  let eligible := eligibleCuts A w k entry
  let inventory := prepare eligible
  let select := CheckedTwoSidePricedFamily.select entry (light A w 1 k)
  let rounds := horizon A w 1 k
  let reachedWidth := BinaryLightPriceHistory.priceWidth rounds (3 * width + 5)
  have reachedPositive : 1 ≤ reachedWidth := by
    simp [reachedWidth, BinaryLightPriceHistory.priceWidth]
  have count : inventory.1.length = eligible.length := by
    simpa only [List.length_map] using congrArg List.length (prepare_value eligible)
  have layout : inventory.2 ≤ eligible.length * (packBudget n + 3) + 1 := prepare_paid eligible
  have oracle (prices : Row (n * n)) (fits : ∀ i : Fin (n * n), StoredBounded prices[i.val] reachedWidth) :
      (recorded inventory.1 prices).1.2.priceUnits + (recorded inventory.1 prices).2 ≤
        queryBudget n reachedWidth eligible.length := by
    rw [← count]
    simpa only [recorded, recordedUsingCount, Nat.add_zero] using recorded_paid inventory.1 prices reachedPositive fits
  have reached := StoredOracleBudget.raiseWith_recorded_paid A w rounds cutoff rate step (recorded inventory.1)
    (BinaryLightCorridorHistory.indexedOracle finProdFinEquiv select) (agrees A w k entry)
    positive weightsFit cutoffFit rateFit stepFit (queryBudget n reachedWidth eligible.length) oracle
  let run := raiseWith A w rounds cutoff rate step (recorded inventory.1)
  change run.1.1.2 + run.1.2.priceUnits + run.2 + (inventory.2 + inventory.1.length) ≤
    BinaryLightCorridorHistory.raisedPriceBudget n rounds width +
      rounds * queryBudget n reachedWidth eligible.length + eligible.length * (packBudget n + 4) + 1
  change run.1.1.2 + run.1.2.priceUnits + run.2 ≤ _ at reached
  rw [count, show packBudget n + 4 = (packBudget n + 3) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

end DirectedFlowCutGap.RetainedCheckedLevelPrices
