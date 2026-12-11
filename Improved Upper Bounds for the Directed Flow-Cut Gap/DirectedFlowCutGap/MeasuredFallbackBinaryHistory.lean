import DirectedFlowCutGap.MeasuredFallbackBinaryControls
import DirectedFlowCutGap.MeasuredFallbackLightMask
import DirectedFlowCutGap.MeasuredFallbackParameterWidths
import DirectedFlowCutGap.MeasuredProcessedFallbackFamily

/-! Use the binary control words and checked forbidden flags in the
original-weight fallback history. -/
namespace DirectedFlowCutGap.MeasuredFallbackBinaryHistory

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded decode)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge)
open RationalOriginalEdgeFamily (floor light horizon)
open MeasuredFallbackBinaryControls (Parameters parameters)
open MeasuredProcessedFallbackFamily (Work)
open StoredPriceOracleHistory (OracleWork)

def build {n : Nat} (A : Adjacency n) (w : Weights n) (k factor : Nat) (words : Parameters) :
    (((RationalWeakFamily.History (Edge n) × Nat) × OracleWork) × Nat) × Nat :=
  let listed := ChargedEdgeThresholdDemands.demands A w
  let candidates := MeasuredFallbackLightMask.prepare A w listed.1 words.cutoff
  let oracle := StoredPriceOracleHistory.orderedOracle A listed.1 candidates.1
  let rounds := StoredCorridorHorizon.build A w k factor
  (StoredPriceOracleHistory.raiseWith A w rounds.1 words.cutoff words.rate words.step oracle,
    listed.2+candidates.2+rounds.2)

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) (k factor : Nat) (words : Parameters)
    (cutoff : (decode words.cutoff).value = floor k (factor : ℚ≥0)) :
    (build A w k factor words).1 =
      (StoredPriceOracleHistory.buildRaisedPrepared A w k factor words.cutoff words.rate words.step).1 := by
  simp only [build,StoredPriceOracleHistory.buildRaisedPrepared,
    MeasuredFallbackLightMask.prepare_exact A w _ words.cutoff (factor : ℚ≥0) cutoff,
    StoredPriceOracleHistory.orderedOracle_value]

def setupBudget (n width k factor demandCount : Nat) : Nat :=
  ChargedEdgeThresholdDemands.demandBudget n width+
    (MeasuredFallbackLightMask.budget n width+StoredCorridorCandidates.maskedReversedBudget n demandCount)+
    StoredCorridorHorizon.budget n k factor width

theorem build_setup_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (k factor : Nat) (words : Parameters)
    (positive : 1 ≤ width) (dim : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) (cutoffFit : StoredBounded words.cutoff width) :
    (build A w k factor words).2 ≤ setupBudget n width k factor (demands A w).length := by
  have listed := ChargedEdgeThresholdDemands.demands_paid A w (fun s t => fit (s,t))
  have flags := MeasuredFallbackLightMask.prepare_paid A w (ChargedEdgeThresholdDemands.demands A w).1 words.cutoff
    positive dim fit cutoffFit
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)] at flags
  exact Nat.add_le_add (Nat.add_le_add listed flags) (StoredCorridorHorizon.build_paid A w k factor positive fit)

def original {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    RationalWeakFamily.History (Edge n) × Work :=
  if factor=0 then (⟨fun _ => 1,[∅]⟩,⟨0,0,⟨0,0,0,0⟩,0⟩)
  else
    let chosen := MeasuredFallbackBinaryControls.choose A w factor
    let words := parameters chosen.1 factor
    let reached := build A w chosen.1 factor words
    (reached.1.1.1.1,⟨chosen.2+words.work+reached.2,reached.1.1.1.2,reached.1.1.2,reached.1.2⟩)

theorem original_value {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    (original A w factor).1 = RationalOriginalEdgeFamily.adaptive A w (factor : ℚ≥0) := by
  by_cases zero : factor=0
  · simp [original,RationalOriginalEdgeFamily.adaptive,zero]
  · simp only [original,RationalOriginalEdgeFamily.adaptive,zero,ite_false,Nat.cast_eq_zero,
      MeasuredFallbackBinaryControls.choose_value]
    let k := RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)
    obtain ⟨cutoff,rate,step⟩ := MeasuredFallbackBinaryControls.parameters_value k factor
    rw [build_value _ _ _ _ _ cutoff,StoredPriceOracleHistory.buildRaisedPrepared_value,
      StoredPriceOracleHistory.buildRaisedRecorded_value,StoredPriceOracleHistory.buildRaised_value]
    rw [BinaryLightCorridorHistory.buildRaised_refines A w _ _ _ _ _ cutoff rate step,
      CountedLightFamilyBuilder.buildCounted_value]

private theorem parameterBudget_mono {lower upper : Nat} (order : lower ≤ upper) :
    MeasuredFallbackBinaryControls.parameterBudget lower ≤ MeasuredFallbackBinaryControls.parameterBudget upper := by
  have step {a b : Nat} (h : a ≤ b) : BinaryRawRational.budget a ≤ BinaryRawRational.budget b :=
    Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left (Nat.add_le_add_right h 3) 2)
  have twice := Nat.mul_le_mul_left 2 order
  have triple := Nat.mul_le_mul_left 3 order
  have encode {a b : Nat} (h : a ≤ b) : 40*(a+2)^2 ≤ 40*(b+2)^2 :=
    Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 2)
  have cutoff :=
    Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (step order) (step twice)) (step triple)) (encode triple)) 6
  have prices := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (step order)) (step twice)) (Nat.mul_le_mul_left 2 (encode twice))) 8
  exact Nat.add_le_add cutoff prices

def controlWidth (n : Nat) : Nat :=
  3*RationalDemandLightFamily.cutoffInputWidth (n*n+n+1) n+1

theorem controlWidth_fits {n k factor : Nat} (scale : k ≤ n*n+n+1) (factorSmall : factor ≤ n) :
    3*RationalDemandLightFamily.cutoffInputWidth k factor+1 ≤ controlWidth n := by
  have inputs := Nat.add_le_add_right
    (Nat.add_le_add (Nat.size_le_size scale) (Nat.size_le_size factorSmall)) 2
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 inputs) 1

def originalBudget (n width k factor demandCount rounds visits : Nat) : Nat :=
  MeasuredFallbackBinaryControls.chooseBudget n width+MeasuredFallbackBinaryControls.parameterBudget width+
    setupBudget n width k factor demandCount+BinaryLightCorridorHistory.raisedPriceBudget n rounds width+
    visits*StoredPriceOracleHistory.corridorBudget n (BinaryLightPriceHistory.priceWidth rounds (3*width+5))+
    (2*visits)*StoredCorridorClosure.checkBudget n demandCount

set_option maxHeartbeats 1000000 in
theorem original_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (inputControl : 3*RationalDemandLightFamily.cutoffInputWidth n factor+1 ≤ width)
    (chosenControl : 3*RationalDemandLightFamily.cutoffInputWidth
      (RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)) factor+1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let k := RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)
    let D := demands A w
    let rounds := horizon A w (factor : ℚ≥0) k
    let visits := rounds*StoredPriceOracleHistory.corridorVisitCap A D (light A w (factor : ℚ≥0) k)
    (original A w factor).2.recorded ≤ originalBudget n width k factor D.length rounds visits := by
  dsimp only [original]
  split
  · exact Nat.zero_le _
  · rw [MeasuredFallbackBinaryControls.choose_value]
    let k := RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)
    let D := demands A w
    let avoid := light A w (factor : ℚ≥0) k
    let rounds := horizon A w (factor : ℚ≥0) k
    let words := parameters k factor
    have positive : 1 ≤ width := (Nat.le_add_left 1 _).trans inputControl
    have dim : n.size ≤ width := by
      unfold RationalDemandLightFamily.cutoffInputWidth at inputControl
      omega
    have choice := MeasuredFallbackBinaryControls.choose_paid A w factor inputControl fit
    obtain ⟨cutoffValue,_,_⟩ := MeasuredFallbackBinaryControls.parameters_value k factor
    obtain ⟨cutoffFit,rateFit,stepFit,wordFee⟩ := MeasuredFallbackBinaryControls.parameters_paid k factor
    have wide := @BinaryFractionalWalkBounds.stored_mono
    have fields := wide cutoffFit chosenControl
    have rate := wide rateFit chosenControl
    have step := wide stepFit chosenControl
    have parameterFits : 3*RationalDemandLightFamily.cutoffInputWidth k factor+1 ≤ width := chosenControl
    have wordPaid := wordFee.trans (parameterBudget_mono (show RationalDemandLightFamily.cutoffInputWidth k factor ≤ width by omega))
    have setup := build_setup_paid A w k factor words positive dim fit fields
    have prepared : (build A w k factor words).1 =
        StoredPriceOracleHistory.raiseWith A w rounds words.cutoff words.rate words.step
          (StoredPriceOracleHistory.prepare A D avoid).1 := by
      rw [build_value A w k factor words cutoffValue]
      simp only [StoredPriceOracleHistory.buildRaisedPrepared,ChargedEdgeThresholdDemands.demands_value,
        StoredCorridorHorizon.build_value,rounds,D,avoid]
    let oracle := (StoredPriceOracleHistory.prepare A D avoid).1
    let expected := StoredPriceOracleHistory.corridorReference A D avoid
    have agrees (prices) : (oracle prices).1.1 = expected (fun i => (decode prices[i.val]).value) := by
      simp only [oracle,expected,StoredPriceOracleHistory.prepare_value,StoredPriceOracleHistory.corridorRecorded_value,
        StoredPriceOracleHistory.corridor_value]
    have updates := StoredPriceOracleHistory.raiseWith_update_paid A w rounds words.cutoff words.rate words.step
      oracle expected agrees positive fit fields rate step
    obtain ⟨visits,closureCount,_,price,closure⟩ :=
      StoredPriceOracleHistory.raiseWith_prepared_paid A w D avoid rounds words.cutoff words.rate words.step
        positive fit fields rate step
    unfold Work.recorded originalBudget
    rw [prepared]
    have exactPrice := price.trans (Nat.mul_le_mul_right _ visits)
    have exactClosure := closure.trans (Nat.mul_le_mul_right _
      (closureCount.trans (Nat.mul_le_mul_left 2 visits)))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add choice wordPaid) setup) updates) exactPrice) exactClosure

theorem original_width_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (factorSmall : factor ≤ n) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    let width := max inputWidth (controlWidth n)
    let k := RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)
    let D := demands A w
    let rounds := horizon A w (factor : ℚ≥0) k
    let visits := rounds*StoredPriceOracleHistory.corridorVisitCap A D (light A w (factor : ℚ≥0) k)
    (original A w factor).2.recorded ≤ originalBudget n width k factor D.length rounds visits := by
  have initial : n ≤ n*n+n+1 := by omega
  have chosen := MeasuredFallbackParameterWidths.scale_le A w factor
  exact original_paid A w factor
    ((controlWidth_fits initial factorSmall).trans (le_max_right ..))
    ((controlWidth_fits chosen factorSmall).trans (le_max_right ..))
    (fun e => BinaryFractionalWalkBounds.stored_mono (fit e) (le_max_left ..))

end DirectedFlowCutGap.MeasuredFallbackBinaryHistory
