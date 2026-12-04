import DirectedFlowCutGap.BinaryLightCorridorHistory
import DirectedFlowCutGap.StoredCorridorTree
import DirectedFlowCutGap.StoredCorridorCandidates
import DirectedFlowCutGap.StoredCorridorHorizon
import DirectedFlowCutGap.ChargedEdgeThresholdDemands

namespace DirectedFlowCutGap.StoredPriceOracleHistory

open scoped NNRat
open BinaryRational (Fraction StoredBounded decode one)
open BinaryLightPriceHistory (History Row priceWidth)
open EncodedRoundingInput (tabulate)
open RationalExactEdgeOracle (Edge)

structure OracleWork where
  priceUnits : ℕ
  visits : ℕ
  closureChecks : ℕ
  priceChecks : ℕ

def OracleWork.add (x y : OracleWork) : OracleWork :=
  ⟨x.priceUnits + y.priceUnits, x.visits + y.visits, x.closureChecks + y.closureChecks,
    x.priceChecks + y.priceChecks⟩

abbrev Oracle (n : ℕ) := Row n → Finset (Fin n) × OracleWork

variable {n : ℕ}

abbrev RecordedOracle (n : ℕ) := Row n → (Finset (Fin n) × OracleWork) × ℕ

def runRecorded (factors : Row n) (oracle : RecordedOracle n) :
    ℕ → (History n × OracleWork) × ℕ
  | 0 =>
    let initial := tabulate (fun _ : Fin n => (one, 1))
    ((⟨initial.1, [], initial.2⟩, ⟨0, 0, 0, 0⟩), 0)
  | t+1 =>
    let prior := runRecorded factors oracle t
    let measured := oracle prior.1.1.prices
    let next := BinaryLightPriceHistory.update prior.1.1.prices factors measured.1.1
    ((⟨next.1, measured.1.1 :: prior.1.1.cuts, prior.1.1.work + next.2 + 2⟩,
      prior.1.2.add measured.1.2), prior.2 + measured.2)

def run (factors : Row n) (oracle : Oracle n) (rounds : ℕ) : History n × OracleWork :=
  (runRecorded factors (fun prices => (oracle prices, 0)) rounds).1

private theorem run_zero (factors : Row n) (oracle : Oracle n) :
    run factors oracle 0 =
      let initial := tabulate (fun _ : Fin n => (one, 1))
      (⟨initial.1, [], initial.2⟩, ⟨0, 0, 0, 0⟩) := rfl

private theorem run_succ (factors : Row n) (oracle : Oracle n) (t : ℕ) :
    run factors oracle (t+1) =
      let prior := run factors oracle t
      let measured := oracle prior.1.prices
      let next := BinaryLightPriceHistory.update prior.1.prices factors measured.1
      (⟨next.1, measured.1 :: prior.1.cuts, prior.1.work + next.2 + 2⟩, prior.2.add measured.2) := rfl

theorem runRecorded_value (factors : Row n) (oracle : RecordedOracle n) (reference : Oracle n)
    (same : ∀ prices, (oracle prices).1 = reference prices) (t : ℕ) :
    (runRecorded factors oracle t).1 = run factors reference t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [runRecorded, run_succ, ih, same]

theorem runRecorded_closure_work_le (factors : Row n) (oracle : RecordedOracle n) (budget : ℕ)
    (paid : ∀ prices, (oracle prices).2 ≤ (oracle prices).1.2.closureChecks * budget) (t : ℕ) :
    (runRecorded factors oracle t).2 ≤ (runRecorded factors oracle t).1.2.closureChecks * budget := by
  induction t with
  | zero => simp [runRecorded]
  | succ t ih =>
    let prior := runRecorded factors oracle t
    let next := oracle prior.1.1.prices
    change prior.2 + next.2 ≤ (prior.1.2.closureChecks + next.1.2.closureChecks) * budget
    rw [Nat.add_mul]
    exact Nat.add_le_add ih (paid prior.1.1.prices)

theorem run_value (factors : Row n) (oracle : Oracle n)
    (reference : (Fin n → ℚ≥0) → Finset (Fin n))
    (same : ∀ prices, (oracle prices).1 = reference (fun i => (decode prices[i.val]).value))
    (t : ℕ) :
    (run factors oracle t).1 = BinaryLightPriceHistory.run factors reference t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run_succ, BinaryLightPriceHistory.run, ih, same]

theorem run_oracle_work_le (factors : Row n) (oracle : Oracle n)
    (reference : (Fin n → ℚ≥0) → Finset (Fin n))
    (same : ∀ prices, (oracle prices).1 = reference (fun i => (decode prices[i.val]).value))
    {factorWidth : ℕ} (fit : ∀ i : Fin n, StoredBounded factors[i.val] factorWidth)
    (limit budget : ℕ)
    (paid : ∀ prices, (∀ i : Fin n, StoredBounded prices[i.val] (priceWidth limit factorWidth)) →
      (oracle prices).2.priceUnits ≤ (oracle prices).2.visits * budget)
    (t : ℕ) (within : t ≤ limit) :
    (run factors oracle t).2.priceUnits ≤ (run factors oracle t).2.visits * budget := by
  induction t with
  | zero => simp [run_zero]
  | succ t ih =>
    let prior := run factors oracle t
    have priorFit : ∀ i : Fin n, StoredBounded prior.1.prices[i.val] (priceWidth limit factorWidth) := by
      rw [show prior.1 = BinaryLightPriceHistory.run factors reference t from
        run_value factors oracle reference same t]
      intro i
      apply BinaryFractionalWalkBounds.stored_mono
        ((BinaryLightPriceHistory.run_bounds factors reference fit t).1 i)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have nextPaid := paid prior.1.prices priorFit
    change prior.2.priceUnits + (oracle prior.1.prices).2.priceUnits ≤
      (prior.2.visits + (oracle prior.1.prices).2.visits) * budget
    rw [Nat.add_mul]
    exact Nat.add_le_add (ih (by omega)) nextPaid

def build (weights : Row n) (rate step : Fraction) (oracle : Oracle n) (rounds : ℕ) :
    History n × OracleWork :=
  let factors := BinaryLightPriceHistory.prepare weights rate step
  let result := run factors.1 oracle rounds
  ({result.1 with work := factors.2 + result.1.work}, result.2)

theorem build_value (weights : Row n) (rate step : Fraction) (oracle : Oracle n)
    (reference : (Fin n → ℚ≥0) → Finset (Fin n))
    (same : ∀ prices, (oracle prices).1 = reference (fun i => (decode prices[i.val]).value))
    (rounds : ℕ) :
    (build weights rate step oracle rounds).1 = BinaryLightPriceHistory.build weights rate step reference rounds := by
  simp only [build, BinaryLightPriceHistory.build, run_value _ oracle reference same]

variable (A : BinaryFractionalWalkOracle.Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n))

def corridor (prices : Row (n*n)) : Finset (Fin (n*n)) × OracleWork :=
  let result := StoredCorridorTree.execute prices A D avoid
  ((result.1.result.getD ∅).map finProdFinEquiv.toEmbedding,
    ⟨result.2, result.1.visits, result.1.closureChecks, result.1.priceChecks⟩)

def corridorReference (prices : Fin (n*n) → ℚ≥0) : Finset (Fin (n*n)) :=
  ((RationalExactEdgeOracle.corridorSearchWork A D avoid
    (fun e => prices (finProdFinEquiv e))).result.getD ∅).map finProdFinEquiv.toEmbedding

theorem corridor_value (prices : Row (n*n)) :
    (corridor A D avoid prices).1 = corridorReference A D avoid (fun i => (decode prices[i.val]).value) := by
  simp only [corridor, corridorReference, StoredCorridorTree.execute_refines]
  rfl

def corridorBudget (n width : ℕ) : ℕ :=
  StoredCorridorTree.nodeBudget (StoredCorridorScore.lowerWidth n width)
    (StoredCorridorScore.scoreBound n width) (StoredCorridorScore.lowerBound n width)

theorem corridor_work_le (prices : Row (n*n)) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded prices[i.val] width) :
    (corridor A D avoid prices).2.priceUnits ≤ (corridor A D avoid prices).2.visits * corridorBudget n width :=
  StoredCorridorTree.execute_price_work_le prices A D avoid positive fit

theorem corridor_build_work_le (weights : Row (n*n)) (rate step : Fraction) (rounds : ℕ)
    {width : ℕ} (w : ∀ i : Fin (n*n), StoredBounded weights[i.val] width)
    (r : StoredBounded rate width) (s : StoredBounded step width) :
    let result := build weights rate step (corridor A D avoid) rounds
    result.2.priceUnits ≤ result.2.visits * corridorBudget n (priceWidth rounds (3*width+5)) := by
  have factorsFit := (BinaryLightPriceHistory.prepare_bounds weights rate step w r s).1
  exact run_oracle_work_le _ (corridor A D avoid) (corridorReference A D avoid)
    (corridor_value A D avoid) factorsFit rounds (corridorBudget n _) (fun prices fit =>
      corridor_work_le A D avoid prices (by simp [priceWidth]) fit) rounds le_rfl


theorem run_calls_le (factors : Row n) (oracle : Oracle n) (cap : ℕ)
    (paid : ∀ prices, let work := (oracle prices).2
      work.visits ≤ cap ∧ work.closureChecks ≤ 2 * work.visits ∧ work.priceChecks ≤ work.visits)
    (t : ℕ) :
    let work := (run factors oracle t).2
    work.visits ≤ t * cap ∧ work.closureChecks ≤ 2 * work.visits ∧ work.priceChecks ≤ work.visits := by
  induction t with
  | zero => simp [run_zero]
  | succ t ih =>
    let prior := run factors oracle t
    let next := (oracle prior.1.prices).2
    obtain ⟨visits, closures, priceChecks⟩ := paid prior.1.prices
    obtain ⟨priorVisits, priorClosures, priorPriceChecks⟩ := ih
    change prior.2.visits + next.visits ≤ (t+1) * cap ∧
      prior.2.closureChecks + next.closureChecks ≤ 2 * (prior.2.visits + next.visits) ∧
      prior.2.priceChecks + next.priceChecks ≤ prior.2.visits + next.visits
    rw [Nat.add_mul, Nat.one_mul]
    refine ⟨Nat.add_le_add priorVisits visits, ?_, Nat.add_le_add priorPriceChecks priceChecks⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add priorClosures closures

def corridorVisitCap : ℕ :=
  2^((RationalExactEdgeOracle.allowedCorridorArcs A D avoid).length+1)

theorem corridor_calls_le (prices : Row (n*n)) :
    let work := (corridor A D avoid prices).2
    work.visits ≤ corridorVisitCap A D avoid ∧ work.closureChecks ≤ 2 * work.visits ∧
      work.priceChecks ≤ work.visits := by
  simp only [corridor, corridorVisitCap, StoredCorridorTree.execute_refines]
  obtain ⟨visits, closures, priceChecks⟩ := RationalExactEdgeOracle.corridorSearchWork_bounds A D avoid
    (fun e => (decode (StoredCorridorScore.price prices e)).value)
  exact ⟨(Nat.le_succ _).trans visits, closures, priceChecks⟩

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalOriginalEdgeFamily (light horizon)

def buildRaised (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) : (RationalWeakFamily.History (Edge n) × ℕ) × OracleWork :=
  let raised := BinaryLightCorridorHistory.raiseWeights A w cutoff
  let result := build raised.1 rate step (corridor A (demands A w) (light A w α k)) (horizon A w α k)
  let index : Edge n ≃ Fin (n*n) := finProdFinEquiv
  ((⟨fun e => (decode result.1.prices[(index e).val]).value,
     result.1.cuts.map (Finset.map index.symm.toEmbedding)⟩, raised.2 + result.1.work), result.2)

theorem buildRaised_value (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) :
    (buildRaised A w α k cutoff rate step).1 = BinaryLightCorridorHistory.buildRaised A w α k cutoff rate step := by
  simp only [buildRaised, build_value _ _ _ _ (corridorReference A (demands A w) (light A w α k))
    (corridor_value A (demands A w) (light A w α k))]
  rfl

theorem buildRaised_work_le (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) {width : ℕ} (positive : 1 ≤ width)
    (hw : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (hc : StoredBounded cutoff width) (hr : StoredBounded rate width) (hs : StoredBounded step width) :
    let work := (buildRaised A w α k cutoff rate step).2
    work.priceUnits ≤ work.visits * corridorBudget n (priceWidth (horizon A w α k) (3*width+5)) := by
  exact corridor_build_work_le A (demands A w) (light A w α k) _ rate step _
    (BinaryLightCorridorHistory.raiseWeights_bounds A w cutoff positive hw hc).1 hr hs

theorem buildRaised_calls_le (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) :
    let work := (buildRaised A w α k cutoff rate step).2
    work.visits ≤ horizon A w α k * corridorVisitCap A (demands A w) (light A w α k) ∧
      work.closureChecks ≤ 2 * work.visits ∧ work.priceChecks ≤ work.visits :=
  run_calls_le _ _ _ (corridor_calls_le A (demands A w) (light A w α k)) _


def corridorRecorded (prices : Row (n*n)) : (Finset (Fin (n*n)) × OracleWork) × ℕ :=
  let result := StoredCorridorTree.executeMeasured prices A D avoid
  (((result.1.1.result.getD ∅).map finProdFinEquiv.toEmbedding,
    ⟨result.1.2, result.1.1.visits, result.1.1.closureChecks, result.1.1.priceChecks⟩), result.2)

theorem corridorRecorded_value (prices : Row (n*n)) :
    (corridorRecorded A D avoid prices).1 = corridor A D avoid prices := by
  simp only [corridorRecorded, corridor, StoredCorridorTree.executeMeasured_price_value]

theorem corridorRecorded_paid (prices : Row (n*n)) :
    (corridorRecorded A D avoid prices).2 ≤ (corridorRecorded A D avoid prices).1.2.closureChecks *
      StoredCorridorClosure.checkBudget n D.length :=
  StoredCorridorTree.executeMeasured_closure_paid prices A D avoid

def buildRecorded (weights : Row n) (rate step : Fraction) (oracle : RecordedOracle n) (rounds : ℕ) :
    (History n × OracleWork) × ℕ :=
  let factors := BinaryLightPriceHistory.prepare weights rate step
  let result := runRecorded factors.1 oracle rounds
  (({result.1.1 with work := factors.2 + result.1.1.work}, result.1.2), result.2)

theorem buildRecorded_value (weights : Row n) (rate step : Fraction) (oracle : RecordedOracle n)
    (reference : Oracle n) (same : ∀ prices, (oracle prices).1 = reference prices) (rounds : ℕ) :
    (buildRecorded weights rate step oracle rounds).1 = build weights rate step reference rounds := by
  simp only [buildRecorded, build, runRecorded_value _ oracle reference same]

private def raiseWith (A : Adjacency n) (w : Weights n) (rounds : ℕ)
    (cutoff rate step : Fraction) (oracle : RecordedOracle (n*n)) :
    ((RationalWeakFamily.History (Edge n) × ℕ) × OracleWork) × ℕ :=
  let raised := BinaryLightCorridorHistory.raiseWeights A w cutoff
  let result := buildRecorded raised.1 rate step oracle rounds
  let index : Edge n ≃ Fin (n*n) := finProdFinEquiv
  (((⟨fun e => (decode result.1.1.prices[(index e).val]).value,
     result.1.1.cuts.map (Finset.map index.symm.toEmbedding)⟩, raised.2 + result.1.1.work), result.1.2), result.2)

def buildRaisedRecorded (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) : ((RationalWeakFamily.History (Edge n) × ℕ) × OracleWork) × ℕ :=
  raiseWith A w (horizon A w α k) cutoff rate step (corridorRecorded A (demands A w) (light A w α k))

theorem buildRaisedRecorded_value (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) :
    (buildRaisedRecorded A w α k cutoff rate step).1 = buildRaised A w α k cutoff rate step := by
  simp only [buildRaisedRecorded, raiseWith, buildRaised,
    buildRecorded_value _ _ _ _ (corridor A (demands A w) (light A w α k))
      (corridorRecorded_value A (demands A w) (light A w α k))]

theorem buildRaisedRecorded_paid (A : Adjacency n) (w : Weights n) (α : ℚ≥0) (k : ℕ)
    (cutoff rate step : Fraction) :
    let result := buildRaisedRecorded A w α k cutoff rate step
    result.2 ≤ result.1.2.closureChecks * StoredCorridorClosure.checkBudget n (demands A w).length :=
  runRecorded_closure_work_le _ _ _ (corridorRecorded_paid A (demands A w) (light A w α k)) _


def prepare (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) : RecordedOracle (n*n) × ℕ :=
  let built := StoredCorridorCandidates.buildReversed A D avoid
  let required := RationalExactEdgeOracle.directDemandArcs A D
  let oracle := fun prices =>
    let result := StoredCorridorTree.executePrepared prices A D required built.1
    (((result.1.1.result.getD ∅).map finProdFinEquiv.toEmbedding,
      ⟨result.1.2, result.1.1.visits, result.1.1.closureChecks, result.1.1.priceChecks⟩), result.2)
  (oracle, built.2)

theorem prepare_value (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (prepare A D avoid).1 = corridorRecorded A D avoid := by
  funext prices
  simp only [prepare, corridorRecorded, StoredCorridorCandidates.buildReversed_value, StoredCorridorTree.executeMeasured]

/-- Also construct the exact ordered demands and horizon with charged
binary arithmetic, sharing the prepared corridor across the reached rounds. -/
def buildRaisedPrepared (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction) : (((RationalWeakFamily.History (Edge n) × ℕ) × OracleWork) × ℕ) × ℕ :=
  let listed := ChargedEdgeThresholdDemands.demands A w
  let prepared := prepare A listed.1 (light A w factor k)
  let rounds := StoredCorridorHorizon.build A w k factor
  (raiseWith A w rounds.1 cutoff rate step prepared.1, listed.2 + prepared.2 + rounds.2)

theorem buildRaisedPrepared_value (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction) :
    (buildRaisedPrepared A w k factor cutoff rate step).1 =
      buildRaisedRecorded A w factor k cutoff rate step := by
  simp only [buildRaisedPrepared, buildRaisedRecorded, ChargedEdgeThresholdDemands.demands_value,
    prepare_value, StoredCorridorHorizon.build_value]

def preparationBudget (n k factor width demands : ℕ) : ℕ :=
  ChargedEdgeThresholdDemands.demandBudget n width + StoredCorridorCandidates.reversedBudget n demands +
    StoredCorridorHorizon.budget n k factor width

theorem buildRaisedPrepared_paid (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (cutoff rate step : Fraction) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (buildRaisedPrepared A w k factor cutoff rate step).2 ≤
      preparationBudget n k factor width (demands A w).length := by
  have listed := ChargedEdgeThresholdDemands.demands_paid A w fit
  have candidates := StoredCorridorCandidates.buildReversed_paid A (ChargedEdgeThresholdDemands.demands A w).1
    (light A w factor k)
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)] at candidates
  exact Nat.add_le_add (Nat.add_le_add listed candidates)
    (StoredCorridorHorizon.build_paid A w k factor positive (fun e => fit e.1 e.2))

end DirectedFlowCutGap.StoredPriceOracleHistory
