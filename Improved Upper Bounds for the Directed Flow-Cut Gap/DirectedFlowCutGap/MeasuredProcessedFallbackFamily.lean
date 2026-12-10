import DirectedFlowCutGap.RationalProcessedCutSupport
import DirectedFlowCutGap.StoredPriceOracleHistory

/-! Apply the stored binary price-update and corridor machinery to the
processed fallback restricted to positive adjusted arcs. -/
namespace DirectedFlowCutGap.MeasuredProcessedFallbackFamily

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalExactEdgeOracle (Edge selectAvoidingWithWork)
open RationalEdgeDecomposition (modifiedWeight originalTotal)
open BinaryRational (Fraction StoredBounded decode)
open StoredPriceOracleHistory (RecordedOracle OracleWork)

private def word (q : ℚ≥0) : Fraction × Nat := BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)

private theorem word_value (q : ℚ≥0) : (decode (word q).1).value = q := by simp [word]

private theorem word_paid {q : ℚ≥0} {width : Nat} (fit : StoredBounded (word q).1 width) :
    (word q).2 ≤ 40*(width+2)^2 := by
  have code := BinaryFractionalRows.stored_raw_bound fit
  rw [word,BinaryRawRational.encode_value] at code
  exact BinaryRawRational.encode_paid code

private def horizon {n : Nat} (A : Adjacency n) (w : Weights n) : Nat × Nat :=
  let summed := MeasuredUnitBudgetPreparation.arcMass A w
  let raw := BinaryRawRational.decode summed.1
  let count := BinaryEdgeFamilyControls.compute n raw.1
  (count.horizon,summed.2+raw.2+count.paid)

private theorem horizon_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (horizon A w).1 = RationalWeakFamily.edgeRounds n (originalTotal A w) := by
  simp only [horizon,BinaryEdgeFamilyControls.compute_horizon,BinaryRawRational.decode_value,
    MeasuredUnitBudgetPreparation.arcMass_value]

private def horizonBudget (n width : Nat) : Nat :=
  let B := n*n*(width+1)+1
  BinaryFractionalRows.sumBound (n*n) width+40*(B+1)^2+BinaryEdgeFamilyControls.budget n B

set_option maxHeartbeats 1000000 in
private theorem horizon_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : (horizon A w).2 ≤ horizonBudget n width := by
  let B := n*n*(width+1)+1
  let sum := MeasuredUnitBudgetPreparation.arcMass A w
  let raw := BinaryRawRational.decode sum.1
  obtain ⟨mass,summed⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds A w positive fit
  have rawFit : raw.1.Bounded B := by
    rw [show raw.1 = decode sum.1 from BinaryRawRational.decode_value sum.1]
    exact BinaryFractionalRows.stored_raw_bound mass
  have rawCost : raw.2 ≤ 40*(B+1)^2 := BinaryRawRational.decode_paid mass
  have control := BinaryEdgeFamilyControls.compute_paid (n := n) raw.1 rawFit
  change sum.2+raw.2+(BinaryEdgeFamilyControls.compute n raw.1).paid ≤
    BinaryFractionalRows.sumBound (n*n) width+40*(B+1)^2+BinaryEdgeFamilyControls.budget n B
  exact Nat.add_le_add (Nat.add_le_add summed rawCost) control

private def preparedFor {n : Nat} (A : Adjacency n) (modified : Weights n) (avoid : Finset (Edge n)) :=
  let listed := ChargedEdgeThresholdDemands.demands A modified
  let oracle := StoredPriceOracleHistory.prepare A listed.1 avoid
  (oracle.1,listed.2+oracle.2)

private def prepared {n : Nat} (A : Adjacency n) (w : Weights n) :=
  preparedFor A (RationalLargeBudgetEdgeFamily.processed w) (RationalProcessedCutSupport.zeroSupport A w)

private def reference {n : Nat} (A : Adjacency n) (w : Weights n) (c : Edge n → ℚ≥0) : Finset (Edge n) :=
  (selectAvoidingWithWork A (demands A (RationalLargeBudgetEdgeFamily.processed w))
    (RationalProcessedCutSupport.zeroSupport A w) c).result.getD ∅

private theorem prepared_value {n : Nat} (A : Adjacency n) (w : Weights n) (prices : BinaryLightPriceHistory.Row (n*n)) :
    ((prepared A w).1 prices).1.1 = BinaryLightCorridorHistory.indexedOracle finProdFinEquiv (reference A w)
      (fun i => (decode prices[i.val]).value) := by
  simp only [prepared,preparedFor,ChargedEdgeThresholdDemands.demands_value,StoredPriceOracleHistory.prepare_value,
    StoredPriceOracleHistory.corridorRecorded_value,StoredPriceOracleHistory.corridor_value,
    StoredPriceOracleHistory.corridorReference,RationalExactEdgeOracle.corridorSearchWork_result,
    BinaryLightCorridorHistory.indexedOracle,reference,RationalExactEdgeOracle.selectAvoidingWithWork_value]

structure Work where
  setup : Nat
  updates : Nat
  priceAndCalls : OracleWork
  closures : Nat

def Work.recorded (work : Work) : Nat :=
  work.setup+work.updates+work.priceAndCalls.priceUnits+work.closures

theorem Work.recorded_le {work : Work} {setup updates visits price closure : Nat}
    (preparation : work.setup ≤ setup) (advance : work.updates ≤ updates)
    (reached : work.priceAndCalls.visits ≤ visits) (checks : work.priceAndCalls.closureChecks ≤ 2*work.priceAndCalls.visits)
    (paid : work.priceAndCalls.priceUnits ≤ work.priceAndCalls.visits*price)
    (closed : work.closures ≤ work.priceAndCalls.closureChecks*closure) :
    work.recorded ≤ setup+updates+visits*price+(2*visits)*closure := by
  have priceWork := paid.trans (Nat.mul_le_mul_right price reached)
  have closureWork := closed.trans (Nat.mul_le_mul_right closure (checks.trans (Nat.mul_le_mul_left 2 reached)))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add preparation advance) priceWork) closureWork

/-- Measure the original horizon, prepare the adjusted-demand corridor once,
and retain separate update, tree and closure counters. Conversion of the
adjusted weight matrix and initial zero-support classification are separate. -/
private def buildNonzero {n : Nat} (A : Adjacency n) (w modified : Weights n) (avoid : Finset (Edge n)) (α : ℚ≥0) :
    RationalWeakFamily.History (Edge n) × Work :=
  let cutoff := word ((n : ℚ≥0)⁻¹)
  let rate := word α
  let step := word ((2*(n : ℚ≥0))⁻¹)
  let inputs := preparedFor A modified avoid
  let rounds := horizon A w
  let measured := StoredPriceOracleHistory.raiseWith A modified rounds.1 cutoff.1 rate.1 step.1 inputs.1
  (measured.1.1.1,⟨cutoff.2+rate.2+step.2+inputs.2+rounds.2,measured.1.1.2,measured.1.2,measured.2⟩)

private def empty {n : Nat} : RationalWeakFamily.History (Edge n) × Work :=
  (⟨fun _ => 1,[∅]⟩,⟨0,0,⟨0,0,0,0⟩,0⟩)

def buildWithSupport {n : Nat} (A : Adjacency n) (w modified : Weights n) (avoid : Finset (Edge n)) (α : ℚ≥0) :
    RationalWeakFamily.History (Edge n) × Work :=
  if α=0 then empty else buildNonzero A w modified avoid α

def build {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) : RationalWeakFamily.History (Edge n) × Work :=
  if α=0 then empty
  else buildNonzero A w (RationalLargeBudgetEdgeFamily.processed w) (RationalProcessedCutSupport.zeroSupport A w) α

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0)
    (valid : HasEdgeRoundingFactor (graph A) (weights (RationalLargeBudgetEdgeFamily.processed w)) (α : ℝ)) :
    (build A w α).1 = (RationalReachedFamilyWork.processed A w α).1 := by
  rw [← RationalProcessedCutSupport.build_value A w α valid]
  unfold build buildNonzero RationalProcessedCutSupport.build
  dsimp only
  split
  · rfl
  · have prepare_eq : (preparedFor A (RationalLargeBudgetEdgeFamily.processed w)
        (RationalProcessedCutSupport.zeroSupport A w)).1 = (prepared A w).1 := rfl
    rw [prepare_eq,StoredPriceOracleHistory.raiseWith_refines _ _ _ _ _ _ _ (reference A w) (prepared_value A w),
      RationalReachedFamilyWork.run_value,horizon_value]
    simp only [word_value,RationalLargeBudgetEdgeFamily.processed_originalWeight]
    rfl

theorem build_updates_paid {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) {width : Nat}
    (positive : 1 ≤ width)
    (adjusted : ∀ e : Edge n, StoredBounded ((RationalLargeBudgetEdgeFamily.processed w)[e.1.val][e.2.val]) width)
    (cutoff : StoredBounded (word ((n : ℚ≥0)⁻¹)).1 width)
    (rate : StoredBounded (word α).1 width) (step : StoredBounded (word ((2*(n : ℚ≥0))⁻¹)).1 width) :
    (build A w α).2.updates ≤ BinaryLightCorridorHistory.raisedPriceBudget n
      (RationalWeakFamily.edgeRounds n (originalTotal A w)) width := by
  simp only [build,buildNonzero,horizon_value]
  split
  · exact Nat.zero_le _
  · exact StoredPriceOracleHistory.raiseWith_update_paid A (RationalLargeBudgetEdgeFamily.processed w) _ _ _ _
      (prepared A w).1 (BinaryLightCorridorHistory.indexedOracle finProdFinEquiv (reference A w))
      (prepared_value A w) positive adjusted cutoff rate step

theorem build_oracle_paid {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) {width : Nat}
    (positive : 1 ≤ width)
    (adjusted : ∀ e : Edge n, StoredBounded ((RationalLargeBudgetEdgeFamily.processed w)[e.1.val][e.2.val]) width)
    (cutoff : StoredBounded (word ((n : ℚ≥0)⁻¹)).1 width)
    (rate : StoredBounded (word α).1 width) (step : StoredBounded (word ((2*(n : ℚ≥0))⁻¹)).1 width) :
    let D := demands A (RationalLargeBudgetEdgeFamily.processed w)
    let avoid := RationalProcessedCutSupport.zeroSupport A w
    let rounds := RationalWeakFamily.edgeRounds n (originalTotal A w)
    let result := (build A w α).2
    let work := result.priceAndCalls
    work.visits ≤ rounds*StoredPriceOracleHistory.corridorVisitCap A D avoid ∧ work.closureChecks ≤ 2*work.visits ∧
      work.priceChecks ≤ work.visits ∧ work.priceUnits ≤ work.visits*StoredPriceOracleHistory.corridorBudget n
        (BinaryLightPriceHistory.priceWidth rounds (3*width+5)) ∧
      result.closures ≤ work.closureChecks*StoredCorridorClosure.checkBudget n D.length := by
  dsimp only [build,buildNonzero]
  split
  · simp [empty]
  · have measured := StoredPriceOracleHistory.raiseWith_prepared_paid A (RationalLargeBudgetEdgeFamily.processed w)
      (demands A (RationalLargeBudgetEdgeFamily.processed w)) (RationalProcessedCutSupport.zeroSupport A w)
      (RationalWeakFamily.edgeRounds n (originalTotal A w)) _ _ _ positive adjusted cutoff rate step
    simpa only [preparedFor,ChargedEdgeThresholdDemands.demands_value,horizon_value] using measured

def setupBudget (n width demands : Nat) : Nat :=
  3*(40*(width+2)^2)+
    (ChargedEdgeThresholdDemands.demandBudget n width+StoredCorridorCandidates.reversedBudget n demands)+horizonBudget n width

theorem build_setup_paid {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) {width : Nat}
    (positive : 1 ≤ width) (original : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (adjusted : ∀ e : Edge n, StoredBounded ((RationalLargeBudgetEdgeFamily.processed w)[e.1.val][e.2.val]) width)
    (cutoff : StoredBounded (word ((n : ℚ≥0)⁻¹)).1 width)
    (rate : StoredBounded (word α).1 width) (step : StoredBounded (word ((2*(n : ℚ≥0))⁻¹)).1 width) :
    (build A w α).2.setup ≤ setupBudget n width (demands A (RationalLargeBudgetEdgeFamily.processed w)).length := by
  let v := RationalLargeBudgetEdgeFamily.processed w
  have listed := ChargedEdgeThresholdDemands.demands_paid A v (fun s t => adjusted (s,t))
  have candidates := StoredCorridorCandidates.buildReversed_paid A (ChargedEdgeThresholdDemands.demands A v).1
    (RationalProcessedCutSupport.zeroSupport A w)
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A v)] at candidates
  have preparedFee : (prepared A w).2 ≤ ChargedEdgeThresholdDemands.demandBudget n width+
      StoredCorridorCandidates.reversedBudget n (demands A v).length := Nat.add_le_add listed candidates
  have controls := horizon_paid A w positive original
  have clocks := Nat.add_le_add (Nat.add_le_add (word_paid cutoff) (word_paid rate)) (word_paid step)
  dsimp only [build,buildNonzero]
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add (Nat.add_le_add (clocks.trans_eq (by ring)) preparedFee) controls

def constructionBudget (n width rounds demands visits : Nat) : Nat :=
  setupBudget n width demands+BinaryLightCorridorHistory.raisedPriceBudget n rounds width+
    visits*StoredPriceOracleHistory.corridorBudget n (BinaryLightPriceHistory.priceWidth rounds (3*width+5))+
    (2*visits)*StoredCorridorClosure.checkBudget n demands

theorem build_recorded_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0)
    (positive : 1 ≤ width) (original : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (adjusted : ∀ e : Edge n, StoredBounded ((RationalLargeBudgetEdgeFamily.processed w)[e.1.val][e.2.val]) width)
    (cutoff : StoredBounded (word ((n : ℚ≥0)⁻¹)).1 width)
    (rate : StoredBounded (word α).1 width) (step : StoredBounded (word ((2*(n : ℚ≥0))⁻¹)).1 width) :
    let D := demands A (RationalLargeBudgetEdgeFamily.processed w)
    let avoid := RationalProcessedCutSupport.zeroSupport A w
    let rounds := RationalWeakFamily.edgeRounds n (originalTotal A w)
    (build A w α).2.recorded ≤ constructionBudget n width rounds D.length
      (rounds*StoredPriceOracleHistory.corridorVisitCap A D avoid) := by
  have setup := build_setup_paid A w α positive original adjusted cutoff rate step
  have update := build_updates_paid A w α positive adjusted cutoff rate step
  obtain ⟨visits,checks,_,prices,closure⟩ := build_oracle_paid A w α positive adjusted cutoff rate step
  exact Work.recorded_le setup update visits checks prices closure

end DirectedFlowCutGap.MeasuredProcessedFallbackFamily
