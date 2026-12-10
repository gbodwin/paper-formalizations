import DirectedFlowCutGap.MeasuredProcessedFallbackFamily
import DirectedFlowCutGap.MeasuredGuardedAlignedDraw
import DirectedFlowCutGap.MeasuredFallbackLight

/-! Both exact-factor fallback branches return their original ordered cuts
while sharing the stored binary corridor, prices and update machinery. -/
namespace DirectedFlowCutGap.MeasuredFallbackFamilyDispatch

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (NearBudget)
open BinaryRational (StoredBounded decode)
open MeasuredProcessedFallbackFamily (Work)

private def word (q : ℚ≥0) := BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)

private theorem word_value (q : ℚ≥0) : (decode (word q).1).value = q := by simp [word]

private theorem word_paid {q : ℚ≥0} {width : Nat} (fit : StoredBounded (word q).1 width) :
    (word q).2 ≤ 40*(width+2)^2 := by
  have bound := BinaryFractionalRows.stored_raw_bound fit
  rw [word,BinaryRawRational.encode_value] at bound
  exact BinaryRawRational.encode_paid bound

private def scaleWithWork {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) : Nat × Nat :=
  let α := word (factor : ℚ≥0)
  let first := word (RationalOriginalEdgeFamily.floor n (factor : ℚ≥0))
  let scale := MeasuredFallbackLight.choose A w α.1 first.1
  (scale.1,α.2+first.2+scale.2)

private theorem scaleWithWork_value {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    (scaleWithWork A w factor).1 = RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0) := by
  rw [scaleWithWork,MeasuredFallbackLight.choose_value,word_value]
  rw [word_value,word_value]

private theorem scaleWithWork_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (α : StoredBounded (word (factor : ℚ≥0)).1 width)
    (initial : StoredBounded (word (RationalOriginalEdgeFamily.floor n (factor : ℚ≥0))).1 width) :
    (scaleWithWork A w factor).2 ≤ 2*(40*(width+2)^2)+MeasuredFallbackLight.chooseBudget n width := by
  have words := Nat.add_le_add (word_paid α) (word_paid initial)
  rw [← two_mul] at words
  exact Nat.add_le_add words (MeasuredFallbackLight.choose_paid A w _ _ positive fit α initial)

def original {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    RationalWeakFamily.History (Edge n) × Work :=
  if factor=0 then (⟨fun _ => 1,[∅]⟩,⟨0,0,⟨0,0,0,0⟩,0⟩)
  else
    let α : ℚ≥0 := factor
    let k := scaleWithWork A w factor
    let cutoff := word (RationalOriginalEdgeFamily.floor k.1 α)
    let rate := word (2*α)
    let step := word (RationalOriginalEdgeFamily.scale k.1)
    let measured := StoredPriceOracleHistory.buildRaisedPrepared A w k.1 factor cutoff.1 rate.1 step.1
    (measured.1.1.1.1,⟨k.2+cutoff.2+rate.2+step.2+measured.2,measured.1.1.1.2,measured.1.1.2,measured.1.2⟩)

theorem original_value {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    (original A w factor).1 = RationalOriginalEdgeFamily.adaptive A w (factor : ℚ≥0) := by
  by_cases zero : factor=0
  · simp [zero,original,RationalOriginalEdgeFamily.adaptive]
  · simp only [original,RationalOriginalEdgeFamily.adaptive,zero,ite_false,Nat.cast_eq_zero,scaleWithWork_value]
    rw [StoredPriceOracleHistory.buildRaisedPrepared_value,StoredPriceOracleHistory.buildRaisedRecorded_value,
      StoredPriceOracleHistory.buildRaised_value]
    rw [BinaryLightCorridorHistory.buildRaised_refines A w _ _ _ _ _ (word_value _) (word_value _) (word_value _),
      CountedLightFamilyBuilder.buildCounted_value]

set_option maxHeartbeats 1200000 in
theorem original_setup_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (factorFit : StoredBounded (word (factor : ℚ≥0)).1 width)
    (initial : StoredBounded (word (RationalOriginalEdgeFamily.floor n (factor : ℚ≥0))).1 width)
    (cutoff : StoredBounded (word (RationalOriginalEdgeFamily.floor
      (RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)) (factor : ℚ≥0))).1 width)
    (rate : StoredBounded (word (2*(factor : ℚ≥0))).1 width)
    (step : StoredBounded (word (RationalOriginalEdgeFamily.scale
      (RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)))).1 width) :
    let scale := RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)
    (original A w factor).2.setup ≤ 5*(40*(width+2)^2)+MeasuredFallbackLight.chooseBudget n width+
      StoredPriceOracleHistory.preparationBudget n scale factor width (demands A w).length := by
  have selection := scaleWithWork_paid A w factor positive fit factorFit initial
  let α : ℚ≥0 := factor
  let k := RationalOriginalEdgeFamily.chooseScale A w α
  let cutoffWord := (word (RationalOriginalEdgeFamily.floor k α)).1
  let rateWord := (word (2*α)).1
  let stepWord := (word (RationalOriginalEdgeFamily.scale k)).1
  have prepared := StoredPriceOracleHistory.buildRaisedPrepared_paid A w k factor
    cutoffWord rateWord stepWord positive (fun s t => fit (s,t))
  dsimp only [original]
  split
  · exact Nat.zero_le _
  · rw [scaleWithWork_value A w factor]
    have final := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add selection (word_paid cutoff)) (word_paid rate))
      (word_paid step)
    have all := Nat.add_le_add final prepared
    exact all.trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem original_history_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (cutoff : StoredBounded (word (RationalOriginalEdgeFamily.floor
      (RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)) (factor : ℚ≥0))).1 width)
    (rate : StoredBounded (word (2*(factor : ℚ≥0))).1 width)
    (step : StoredBounded (word (RationalOriginalEdgeFamily.scale
      (RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)))).1 width) :
    let α : ℚ≥0 := factor
    let k := RationalOriginalEdgeFamily.chooseScale A w α
    let D := demands A w
    let avoid := RationalOriginalEdgeFamily.light A w α k
    let rounds := RationalOriginalEdgeFamily.horizon A w α k
    let result := (original A w factor).2
    let work := result.priceAndCalls
    result.updates ≤ BinaryLightCorridorHistory.raisedPriceBudget n rounds width ∧
      work.visits ≤ rounds*StoredPriceOracleHistory.corridorVisitCap A D avoid ∧ work.closureChecks ≤ 2*work.visits ∧
      work.priceChecks ≤ work.visits ∧ work.priceUnits ≤ work.visits*StoredPriceOracleHistory.corridorBudget n
        (BinaryLightPriceHistory.priceWidth rounds (3*width+5)) ∧
      result.closures ≤ work.closureChecks*StoredCorridorClosure.checkBudget n D.length := by
  dsimp only [original]
  split
  · simp
  · rw [scaleWithWork_value A w factor]
    simp only [StoredPriceOracleHistory.buildRaisedPrepared,ChargedEdgeThresholdDemands.demands_value,
      StoredCorridorHorizon.build_value]
    let α : ℚ≥0 := factor
    let k := RationalOriginalEdgeFamily.chooseScale A w α
    let D := demands A w
    let avoid := RationalOriginalEdgeFamily.light A w α k
    let rounds := RationalOriginalEdgeFamily.horizon A w α k
    let cutoffWord := (word (RationalOriginalEdgeFamily.floor k α)).1
    let rateWord := (word (2*α)).1
    let stepWord := (word (RationalOriginalEdgeFamily.scale k)).1
    let oracle := (StoredPriceOracleHistory.prepare A D avoid).1
    let choose := StoredPriceOracleHistory.corridorReference A D avoid
    have value (prices) : (oracle prices).1.1 = choose (fun i => (decode prices[i.val]).value) := by
      simp only [oracle,choose,StoredPriceOracleHistory.prepare_value,StoredPriceOracleHistory.corridorRecorded_value,
        StoredPriceOracleHistory.corridor_value]
    have updates := StoredPriceOracleHistory.raiseWith_update_paid A w rounds cutoffWord rateWord stepWord
      oracle choose value positive fit cutoff rate step
    have prices := StoredPriceOracleHistory.raiseWith_prepared_paid A w D avoid rounds cutoffWord rateWord stepWord
      positive fit cutoff rate step
    exact ⟨updates,prices⟩

def originalBudget (n width scale factor demands rounds visits : Nat) : Nat :=
  5*(40*(width+2)^2)+MeasuredFallbackLight.chooseBudget n width+
    StoredPriceOracleHistory.preparationBudget n scale factor width demands+
    BinaryLightCorridorHistory.raisedPriceBudget n rounds width+
    visits*StoredPriceOracleHistory.corridorBudget n (BinaryLightPriceHistory.priceWidth rounds (3*width+5))+
    (2*visits)*StoredCorridorClosure.checkBudget n demands

theorem original_recorded_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (factorFit : StoredBounded (word (factor : ℚ≥0)).1 width)
    (initial : StoredBounded (word (RationalOriginalEdgeFamily.floor n (factor : ℚ≥0))).1 width)
    (cutoff : StoredBounded (word (RationalOriginalEdgeFamily.floor
      (RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)) (factor : ℚ≥0))).1 width)
    (rate : StoredBounded (word (2*(factor : ℚ≥0))).1 width)
    (step : StoredBounded (word (RationalOriginalEdgeFamily.scale
      (RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)))).1 width) :
    let α : ℚ≥0 := factor
    let k := RationalOriginalEdgeFamily.chooseScale A w α
    let D := demands A w
    let avoid := RationalOriginalEdgeFamily.light A w α k
    let rounds := RationalOriginalEdgeFamily.horizon A w α k
    (original A w factor).2.recorded ≤ originalBudget n width k factor D.length rounds
      (rounds*StoredPriceOracleHistory.corridorVisitCap A D avoid) := by
  have setup := original_setup_paid A w factor positive fit factorFit initial cutoff rate step
  obtain ⟨updates,visits,checks,_,prices,closures⟩ := original_history_paid A w factor positive fit cutoff rate step
  exact Work.recorded_le setup updates visits checks prices closures

structure Result (n : Nat) where
  cuts : List (Finset (Edge n))
  factorWork : Nat
  historyWork : Option Work

def Result.recorded {n : Nat} (result : Result n) : Nat :=
  result.factorWork+(result.historyWork.map Work.recorded).getD 0

private def processed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let reached := RationalInstanceEdgeFactor.leastSupportedWithBinaryWork A (RationalLargeBudgetEdgeFamily.processed w)
  let measured := MeasuredProcessedFallbackFamily.build A w (reached.1 : ℚ≥0)
  ⟨measured.1.cuts,reached.2.2,some measured.2⟩

private theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  let v := RationalLargeBudgetEdgeFamily.processed w
  have valid : HasEdgeRoundingFactor (graph A) (weights v) ((RationalInstanceEdgeFactor.least A v : ℚ≥0) : ℝ) := by
    rw [NNRat.cast_natCast]
    exact RationalInstanceEdgeFactor.least_valid A v
  simp only [processed,RationalInstanceEdgeFactor.binary_factor_exact]
  rw [MeasuredProcessedFallbackFamily.build_value _ _ _ valid,RationalReachedFamilyWork.processed_value]
  simp only [RationalLargeBudgetEdgeFamily.family,RationalLargeBudgetEdgeFamily.factor,
    RationalInstanceEdgeFactor.leastSupported_eq,Nat.cast_eq_zero]
  rfl

private def unprocessed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let reached := RationalInstanceEdgeFactor.leastSupportedWithBinaryWork A w
  let measured := original A w reached.1
  ⟨measured.1.cuts,reached.2.2,some measured.2⟩

private theorem unprocessed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (unprocessed A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  simp only [unprocessed,original_value,RationalInstanceEdgeFactor.binary_factor_exact,
    RationalDerivedEdgeFamily.family,RationalDerivedEdgeFamily.factor]

def select {n : Nat} {α : Type} (A : Adjacency n) (w : Weights n)
    (short : List (Finset (Edge n)) → α) (adjusted original : Unit → α) : α :=
  let total := originalTotal A w
  if 2 ≤ n ∧ total = 1 then short (RationalUnitBudgetEdgeFamily.cuts A w)
  else if 2 ≤ n ∧ NearBudget n total then short (RationalNearUnitEdgeFamily.cuts A w)
  else match RationalResidualGuardedEdgeFamily.singleton A w with
  | some X => short [X]
  | none =>
    if RationalResidualGuardedEdgeFamily.useResidualBudget A w then adjusted ()
    else if RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w then adjusted ()
    else original ()

theorem select_value {n : Nat} {α : Type} (A : Adjacency n) (w : Weights n)
    (short : List (Finset (Edge n)) → α) (adjusted original : Unit → α)
    (value : α → List (Finset (Edge n))) (shortExact : ∀ C, value (short C)=C)
    (adjustedExact : value (adjusted ())=(RationalLargeBudgetEdgeFamily.family A w).cuts)
    (originalExact : value (original ())=(RationalDerivedEdgeFamily.family A w).cuts) :
    value (select A w short adjusted original) = RationalOriginalEdgeSampler.cuts A w := by
  unfold select RationalOriginalEdgeSampler.cuts RationalResidualGuardedEdgeFamily.cuts
    RationalGuardedLargeBudgetEdgeFamily.family
  dsimp only
  split
  · exact shortExact _
  · split
    · exact shortExact _
    · cases RationalResidualGuardedEdgeFamily.singleton A w with
      | some X => exact shortExact _
      | none =>
        by_cases residual : RationalResidualGuardedEdgeFamily.useResidualBudget A w = true
        · simpa only [residual,ite_true] using adjustedExact
        · by_cases large : RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w = true
          · simpa only [residual,large,Bool.false_eq_true,ite_false,ite_true] using adjustedExact
          · simpa only [residual,large,Bool.false_eq_true,ite_false] using originalExact

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  select A w (fun cuts => ⟨cuts,0,none⟩) (fun _ => processed A w) (fun _ => unprocessed A w)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  select_value A w _ _ _ Result.cuts (fun _ => rfl) (processed_value A w) (unprocessed_value A w)

theorem cuts_factorWork {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).factorWork = (RationalEliminationFamilyDispatch.cutsWithBinaryWork A w).2 := by
  unfold cuts select RationalEliminationFamilyDispatch.cutsWithBinaryWork
    RationalEliminationFamilyDispatch.cutsViaFactor
  dsimp only
  split
  · rfl
  · split
    · rfl
    · cases RationalResidualGuardedEdgeFamily.singleton A w with
      | some X => rfl
      | none =>
        dsimp only
        split
        · rfl
        · split <;> rfl

private def fallback : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w => let measured := cuts A w; (measured.cuts,measured.recorded)

/-- Draw the same literal frame with separate measured fallback arithmetic.
The ledger includes the stored history's setup, reached price updates,
price search and closure work as well as the exact factor's scalar work. -/
def drawSource (source tape : BinaryArithmetic.Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork fallback source tape

theorem drawSource_value (source tape : BinaryArithmetic.Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

theorem drawSource_invalid {source tape : BinaryArithmetic.Bits}
    (invalid : MeasuredRescaleWire.unpack source = none) : (drawSource source tape).2=0 := by
  simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
    MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,invalid,Option.map_none]

end DirectedFlowCutGap.MeasuredFallbackFamilyDispatch
