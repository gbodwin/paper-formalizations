import DirectedFlowCutGap.MeasuredFallbackFactorSearch
import DirectedFlowCutGap.MeasuredFallbackFamilyDispatch
import DirectedFlowCutGap.MeasuredFallbackProcessedWeights
import DirectedFlowCutGap.MeasuredFallbackParameterWidths

/-! Connect the measured adjusted table, exact factor search and stored
history to the same original-budget literal draw. -/
namespace DirectedFlowCutGap.MeasuredFallbackConstruction

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal)
open BinaryRational (StoredBounded)

structure Result (n : Nat) where
  cuts : List (Finset (Edge n))
  weightPreparation : Nat
  factorSetup : Nat
  trialWork : Nat
  historyWork : Nat

def Result.recorded {n : Nat} (result : Result n) : Nat :=
  result.weightPreparation+result.factorSetup+result.trialWork+result.historyWork

def processed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let adjusted := MeasuredFallbackProcessedWeights.build w
  let support := MeasuredFallbackSupport.build A adjusted.1
  let factor := MeasuredFallbackFactorSearch.runWithSupport A adjusted.1 support
  let measured := MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted.1 support.zero (factor.factor : ℚ≥0)
  ⟨measured.1.cuts,adjusted.2,factor.setup,factor.trialWork,measured.2.recorded⟩

theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let k := RationalInstanceEdgeFactor.least A adjusted
  have support : (MeasuredFallbackSupport.build A adjusted).zero = RationalProcessedCutSupport.zeroSupport A w := by
    simp only [MeasuredFallbackSupport.build_zero,adjusted,RationalLargeBudgetEdgeFamily.processed_originalWeight,
      RationalProcessedCutSupport.zeroSupport]
  have valid : HasEdgeRoundingFactor (graph A) (weights adjusted) ((k : ℚ≥0) : ℝ) := by
    rw [NNRat.cast_natCast]
    exact RationalInstanceEdgeFactor.least_valid A adjusted
  simp only [processed,MeasuredFallbackProcessedWeights.build_value]
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted (MeasuredFallbackSupport.build A adjusted).zero
    ((MeasuredFallbackFactorSearch.run A adjusted).factor : ℚ≥0)).1.cuts = _
  rw [support,MeasuredFallbackFactorSearch.run_factor_exact]
  change (MeasuredProcessedFallbackFamily.build A w (k : ℚ≥0)).1.cuts = _
  rw [MeasuredProcessedFallbackFamily.build_value _ _ _ valid,RationalReachedFamilyWork.processed_value]
  simp only [RationalLargeBudgetEdgeFamily.family,RationalLargeBudgetEdgeFamily.factor,
    RationalInstanceEdgeFactor.leastSupported_eq,Nat.cast_eq_zero,k,adjusted]

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let factor := MeasuredFallbackFactorSearch.run A w
  let measured := MeasuredFallbackFamilyDispatch.original A w factor.factor
  ⟨measured.1.cuts,0,factor.setup,factor.trialWork,measured.2.recorded⟩

theorem ordinary_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  simp only [ordinary,MeasuredFallbackFamilyDispatch.original_value,MeasuredFallbackFactorSearch.run_factor_exact,
    RationalDerivedEdgeFamily.family,RationalDerivedEdgeFamily.factor]

private theorem factor_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    (MeasuredFallbackFactorSearch.run A w).factor ≤ n := by
  rw [MeasuredFallbackFactorSearch.run_factor_exact]
  exact (RationalInstanceEdgeFactor.least_le_endpointCap A w).trans (RationalInstanceEdgeFactor.endpointCap_le_vertices A w)

def factorBudget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  let hi := RationalInstanceEdgeFactor.endpointCap A w
  let count := (RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w).length
  MeasuredFallbackFactorSearch.setupBudget n width (demands A w).length+
    (hi.log2+1)*MeasuredFallbackFactorSearch.perTrialBudget (RationalInstanceEdgeFactor.supportDimension A w) count width

private theorem factor_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (nLe : n ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let factor := MeasuredFallbackFactorSearch.run A w
    factor.setup+factor.trialWork ≤ factorBudget A w width :=
  Nat.add_le_add (MeasuredFallbackFactorSearch.run_setup_paid A w positive fit)
    (MeasuredFallbackFactorSearch.run_trialWork_paid A w positive
      (nLe.trans width.lt_two_pow_self.le) fit)

def ordinaryBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  let width := max inputWidth (MeasuredFallbackParameterWidths.width n)
  let factor := (MeasuredFallbackFactorSearch.run A w).factor
  let α : ℚ≥0 := factor
  let k := RationalOriginalEdgeFamily.chooseScale A w α
  let D := demands A w
  let avoid := RationalOriginalEdgeFamily.light A w α k
  let rounds := RationalOriginalEdgeFamily.horizon A w α k
  factorBudget A w width+MeasuredFallbackFamilyDispatch.originalBudget n width k factor D.length rounds
    (rounds*StoredPriceOracleHistory.corridorVisitCap A D avoid)

theorem ordinary_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    (ordinary A w).recorded ≤ ordinaryBudget A w inputWidth := by
  let width := max inputWidth (MeasuredFallbackParameterWidths.width n)
  let factor := (MeasuredFallbackFactorSearch.run A w).factor
  have cap : n ≤ MeasuredFallbackParameterWidths.width n := by
    have clock : n ≤ 4*(n+1) := by omega
    have product : 4*(n+1) ≤ 4*(n+1)*(n*n+n+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact clock.trans (product.trans (Nat.le_add_right ..))
  have wide : MeasuredFallbackParameterWidths.width n ≤ width := le_max_right ..
  have positive : 1 ≤ width := (show 1 ≤ MeasuredFallbackParameterWidths.width n by unfold MeasuredFallbackParameterWidths.width; omega).trans wide
  have fields (e : Edge n) : StoredBounded w[e.1.val][e.2.val] width :=
    BinaryFractionalWalkBounds.stored_mono (fit e) (le_max_left ..)
  obtain ⟨α,initial,cutoff,rate,step⟩ := MeasuredFallbackParameterWidths.original A w (factor_le A w)
  have family := MeasuredFallbackFamilyDispatch.original_recorded_paid A w factor positive fields
    (BinaryFractionalWalkBounds.stored_mono α wide) (BinaryFractionalWalkBounds.stored_mono initial wide)
    (BinaryFractionalWalkBounds.stored_mono cutoff wide) (BinaryFractionalWalkBounds.stored_mono rate wide)
    (BinaryFractionalWalkBounds.stored_mono step wide)
  simpa only [ordinary,Result.recorded,Nat.zero_add,ordinaryBudget,width,factor] using
    (Nat.add_le_add (factor_paid A w positive (cap.trans wide) fields) family)

def processedBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let width := MeasuredFallbackProcessedWeights.widthFor n inputWidth+4
  let D := demands A adjusted
  let avoid := RationalProcessedCutSupport.zeroSupport A w
  let rounds := RationalWeakFamily.edgeRounds n (originalTotal A w)
  MeasuredFallbackProcessedWeights.budget n inputWidth+factorBudget A adjusted width+
    MeasuredProcessedFallbackFamily.constructionBudget n width rounds D.length
      (rounds*StoredPriceOracleHistory.corridorVisitCap A D avoid)

theorem processed_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    (processed A w).recorded ≤ processedBudget A w inputWidth := by
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let width := MeasuredFallbackProcessedWeights.widthFor n inputWidth+4
  let factor := (MeasuredFallbackFactorSearch.run A adjusted).factor
  have support : (MeasuredFallbackSupport.build A adjusted).zero = RationalProcessedCutSupport.zeroSupport A w := by
    simp only [MeasuredFallbackSupport.build_zero,adjusted,RationalLargeBudgetEdgeFamily.processed_originalWeight,
      RationalProcessedCutSupport.zeroSupport]
  have clock : 2*n+1 ≤ width := (show 2*n+1 ≤ 2*n+2 by omega).trans
    ((le_max_left (2*n+2) inputWidth).trans (Nat.le_add_right ..))
  have positive : 1 ≤ width := (show 1 ≤ 2*n+1 by omega).trans clock
  have original (e : Edge n) : StoredBounded w[e.1.val][e.2.val] width :=
    BinaryFractionalWalkBounds.stored_mono (fit e) ((le_max_right (2*n+2) inputWidth).trans (Nat.le_add_right ..))
  obtain ⟨fields,preparation⟩ := MeasuredFallbackProcessedWeights.build_paid w fit
  rw [MeasuredFallbackProcessedWeights.build_value] at fields
  obtain ⟨cutoff,rate,step⟩ := MeasuredFallbackParameterWidths.processed (factor_le A adjusted)
  have family := MeasuredProcessedFallbackFamily.build_recorded_paid A w (factor : ℚ≥0) positive original fields
    (BinaryFractionalWalkBounds.stored_mono cutoff clock) (BinaryFractionalWalkBounds.stored_mono rate clock)
    (BinaryFractionalWalkBounds.stored_mono step clock)
  have leastWork := factor_paid A adjusted positive ((show n ≤ 2*n+1 by omega).trans clock) fields
  simp only [processed,Result.recorded,MeasuredFallbackProcessedWeights.build_value]
  change (MeasuredFallbackProcessedWeights.build w).2+(MeasuredFallbackFactorSearch.run A adjusted).setup+
    (MeasuredFallbackFactorSearch.run A adjusted).trialWork+
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted (MeasuredFallbackSupport.build A adjusted).zero
      (factor : ℚ≥0)).2.recorded ≤ _
  rw [support,Nat.add_assoc (MeasuredFallbackProcessedWeights.build w).2]
  exact Nat.add_le_add (Nat.add_le_add preparation leastWork) family

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackFamilyDispatch.select A w (fun C => ⟨C,0,0,0,0⟩) (fun _ => processed A w) (fun _ => ordinary A w)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl) (processed_value A w) (ordinary_value A w)

def budget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  max (ordinaryBudget A w width) (processedBudget A w width)

theorem cuts_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : (cuts A w).recorded ≤ budget A w width := by
  have original := (ordinary_paid A w fit).trans (le_max_left _ (processedBudget A w width))
  have adjusted := (processed_paid A w fit).trans (le_max_right (ordinaryBudget A w width) _)
  dsimp only [cuts,MeasuredFallbackFamilyDispatch.select]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · cases RationalResidualGuardedEdgeFamily.singleton A w with
      | some X => exact Nat.zero_le _
      | none =>
        dsimp only
        split
        · exact adjusted
        · split
          · exact adjusted
          · exact original

private def fallback : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w => let computed := cuts A w; (computed.cuts,computed.recorded)

def drawSource (source tape : BinaryArithmetic.Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork fallback source tape

theorem drawSource_value (source tape : BinaryArithmetic.Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

theorem drawSource_invalid {source tape : BinaryArithmetic.Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSource source tape).2=0 := by
  simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
    MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,invalid,Option.map_none]

theorem drawSource_paid {source tape : BinaryArithmetic.Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (drawSource source tape).2 ≤ budget A w source.length :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid fallback decoded (cuts_paid A w
    (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))

end DirectedFlowCutGap.MeasuredFallbackConstruction
