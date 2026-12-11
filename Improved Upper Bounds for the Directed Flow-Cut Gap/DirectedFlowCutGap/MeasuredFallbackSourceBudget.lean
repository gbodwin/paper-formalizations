import DirectedFlowCutGap.MeasuredFallbackConstruction
import DirectedFlowCutGap.MeasuredFallbackHorizonBound

/-! Upper envelopes use only literal length and explicit numeric bounds
for the dimensions of reached recorded operations. -/
namespace DirectedFlowCutGap.MeasuredFallbackSourceBudget

open BinaryArithmetic (Bits)
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge allowedCorridorArcs)

private def maxUpTo (cap : Nat) (f : Nat → Nat) : Nat :=
  (List.range (cap+1)).foldr (fun i value => max (f i) value) 0

private theorem value_le_maxUpTo {n cap : Nat} (small : n ≤ cap) (f : Nat → Nat) : f n ≤ maxUpTo cap f := by
  have bound (indices : List Nat) (contains : n ∈ indices) :
      f n ≤ indices.foldr (fun i value => max (f i) value) 0 := by
    induction indices with
    | nil => simp at contains
    | cons i tail ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp contains with rfl | rest
      · exact le_max_left ..
      · exact (ih rest).trans (le_max_right ..)
  exact bound _ (List.mem_range.mpr (Nat.lt_succ_of_le small))

def tableEnvelope (length width : Nat) (fee : Nat → Nat → Nat) : Nat :=
  maxUpTo length (fun n => maxUpTo width (fee n))

theorem tableEnvelope_le {n length width bound : Nat} (dim : n ≤ length) (fits : width ≤ bound)
    (fee : Nat → Nat → Nat) : fee n width ≤ tableEnvelope length bound fee :=
  (value_le_maxUpTo fits (fee n)).trans (value_le_maxUpTo dim (fun j => maxUpTo bound (fee j)))

private theorem demand_count {n : Nat} (A : Adjacency n) (w : Weights n) : (demands A w).length ≤ n*n := by
  unfold demands
  exact (List.length_filter_le ..).trans_eq (by simp [List.length_flatMap])

private theorem perTrial_mono {a A c C w W : Nat} (dim : a ≤ A) (cuts : c ≤ C) (width : w ≤ W) :
    MeasuredFallbackFactorSearch.perTrialBudget a c w ≤ MeasuredFallbackFactorSearch.perTrialBudget A C W := by
  have before := MeasuredSignedRational.stepBudget_mono (Nat.add_le_add_right width 1)
  have after := MeasuredSignedRational.stepBudget_mono (show 3*(w+1)+2 ≤ 3*(W+1)+2 by omega)
  have output : MeasuredFallbackTrialRows.outputWidth w ≤ MeasuredFallbackTrialRows.outputWidth W := by
    unfold MeasuredFallbackTrialRows.outputWidth
    omega
  have eliminated := MeasuredBinaryElimination.workBudget_monotone dim (Nat.add_le_add dim cuts) output
  unfold MeasuredFallbackFactorSearch.perTrialBudget MeasuredFallbackTrialRows.budgetUsing
  gcongr

private def factorSetup (vertices width : Nat) : Nat :=
  maxUpTo vertices (fun n => maxUpTo (vertices*vertices) (fun d => maxUpTo width (fun w =>
    MeasuredFallbackFactorSearch.setupBudget n w d)))

def factorBudget (vertices width : Nat) : Nat :=
  factorSetup vertices width+(vertices.log2+1)*
    MeasuredFallbackFactorSearch.perTrialBudget (vertices*vertices) (2^(vertices*vertices)) width

theorem factorBudget_le {n N w W : Nat} (A : Adjacency n) (weights : Weights n) (dim : n ≤ N) (width : w ≤ W) :
    MeasuredFallbackConstruction.factorBudget A weights w ≤ factorBudget N W := by
  have cells := Nat.mul_le_mul dim dim
  have demandsFit := (demand_count A weights).trans cells
  have setup : MeasuredFallbackFactorSearch.setupBudget n w (demands A weights).length ≤ factorSetup N W :=
    (value_le_maxUpTo width (fun b => MeasuredFallbackFactorSearch.setupBudget n b (demands A weights).length)).trans
      ((value_le_maxUpTo demandsFit (fun d => maxUpTo W (fun b => MeasuredFallbackFactorSearch.setupBudget n b d))).trans
        (value_le_maxUpTo dim (fun j => maxUpTo (N*N) (fun d => maxUpTo W (fun b =>
          MeasuredFallbackFactorSearch.setupBudget j b d)))))
  have ambient (S : Finset (Edge n)) : S.card ≤ n*n := by
    simpa only [Edge,Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ S
  have cols : RationalInstanceEdgeFactor.supportDimension A weights ≤ N*N := by
    rw [RationalInstanceEdgeFactor.supportDimension_eq]
    exact (ambient _).trans cells
  have cuts : (RationalInstanceEdgeFactor.supportedMinimalCutsLocal A weights).length ≤ 2^(N*N) := by
    unfold RationalInstanceEdgeFactor.supportedMinimalCutsLocal
    exact (List.length_filter_le ..).trans ((RationalExactEdgeOracle.candidates_length_le _ _ _).trans
      (Nat.pow_le_pow_right (by decide) cells))
  have calls : (RationalInstanceEdgeFactor.endpointCap A weights).log2+1 ≤ N.log2+1 := by
    simpa only [Nat.log2_eq_log_two] using Nat.add_le_add_right (Nat.log_mono_right (b := 2)
      ((RationalInstanceEdgeFactor.endpointCap_le_vertices A weights).trans dim)) 1
  exact Nat.add_le_add setup (Nat.mul_le_mul calls (perTrial_mono cols cuts width))

private theorem arc_count {n : Nat} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (allowedCorridorArcs A D avoid).length ≤ n*n := by
  unfold allowedCorridorArcs
  exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans
    ((List.length_filter_le ..).trans_eq (by simp [RetainedTapeInput.allPairs])))

private def visitsBound (length : Nat) : Nat :=
  RationalHorizonSourceBudget.budget length*2^(length*length+1)

private theorem visits_le {n L rounds : Nat} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n))
    (dim : n ≤ L) (roundBound : rounds ≤ RationalHorizonSourceBudget.budget L) :
    rounds*StoredPriceOracleHistory.corridorVisitCap A D avoid ≤ visitsBound L :=
  Nat.mul_le_mul roundBound (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right ((arc_count A D avoid).trans (Nat.mul_le_mul dim dim)) 1))

private theorem ordinary_visits {n w k f d r v V : Nat} (bound : v ≤ V) :
    MeasuredFallbackFamilyDispatch.originalBudget n w k f d r v ≤
      MeasuredFallbackFamilyDispatch.originalBudget n w k f d r V := by
  unfold MeasuredFallbackFamilyDispatch.originalBudget
  gcongr

private theorem processed_visits {n w d r v V : Nat} (bound : v ≤ V) :
    MeasuredProcessedFallbackFamily.constructionBudget n w r d v ≤
      MeasuredProcessedFallbackFamily.constructionBudget n w r d V := by
  unfold MeasuredProcessedFallbackFamily.constructionBudget
  gcongr

private def historyEnvelope (L W : Nat) (fee : Nat → Nat → Nat → Nat → Nat) : Nat :=
  maxUpTo L (fun n => maxUpTo W (fun w => maxUpTo (L*L) (fun d =>
    maxUpTo (RationalHorizonSourceBudget.budget L) (fee n w d))))

private theorem history_le {n L w W d r : Nat} (dim : n ≤ L) (width : w ≤ W) (demand : d ≤ L*L)
    (rounds : r ≤ RationalHorizonSourceBudget.budget L) (fee : Nat → Nat → Nat → Nat → Nat) :
    fee n w d r ≤ historyEnvelope L W fee :=
  calc
    _ ≤ maxUpTo (RationalHorizonSourceBudget.budget L) (fee n w d) := value_le_maxUpTo rounds (fee n w d)
    _ ≤ maxUpTo (L*L) (fun i => maxUpTo (RationalHorizonSourceBudget.budget L) (fee n w i)) :=
      value_le_maxUpTo demand (fun i => maxUpTo (RationalHorizonSourceBudget.budget L) (fee n w i))
    _ ≤ maxUpTo W (fun u => maxUpTo (L*L) (fun i => maxUpTo (RationalHorizonSourceBudget.budget L) (fee n u i))) :=
      value_le_maxUpTo width (fun u => maxUpTo (L*L) (fun i =>
        maxUpTo (RationalHorizonSourceBudget.budget L) (fee n u i)))
    _ ≤ historyEnvelope L W fee :=
      value_le_maxUpTo dim (fun j => maxUpTo W (fun u => maxUpTo (L*L) (fun i =>
        maxUpTo (RationalHorizonSourceBudget.budget L) (fee j u i))))

private abbrev HistoryFee := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

private def originalFee (fee : HistoryFee) (L n w d r : Nat) : Nat :=
  maxUpTo L (fun f => maxUpTo (L*L) (fun k => fee n w k f d r (visitsBound L)))

private theorem originalFee_le (fee : HistoryFee) {n L w k f d r v : Nat}
    (mono : Monotone (fee n w k f d r)) (factor : f ≤ L) (scale : k ≤ L*L)
    (visits : v ≤ visitsBound L) :
    fee n w k f d r v ≤ originalFee fee L n w d r :=
  calc
    _ ≤ fee n w k f d r (visitsBound L) := mono visits
    _ ≤ maxUpTo (L*L) (fun j => fee n w j f d r (visitsBound L)) :=
      value_le_maxUpTo scale (fun j => fee n w j f d r (visitsBound L))
    _ ≤ originalFee fee L n w d r := value_le_maxUpTo factor (fun g =>
      maxUpTo (L*L) (fun j => fee n w j g d r (visitsBound L)))

private def originalWidth (L : Nat) : Nat := max L (MeasuredFallbackParameterWidths.width L)

private def processedWidth (L : Nat) : Nat := MeasuredFallbackProcessedWeights.widthFor L L+4

def originalEnvelopeFor (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (L W : Nat) : Nat :=
  factorBudget L W+historyEnvelope L W (originalFee fee L)

private def originalEnvelope (L : Nat) : Nat :=
  originalEnvelopeFor MeasuredFallbackFamilyDispatch.originalBudget L (originalWidth L)

private def processedEnvelope (L : Nat) : Nat :=
  maxUpTo L (fun n => MeasuredFallbackProcessedWeights.budget n L)+factorBudget L (processedWidth L)+
    historyEnvelope L (processedWidth L) (fun n w d r =>
      MeasuredProcessedFallbackFamily.constructionBudget n w r d (visitsBound L))

/-- A bound depending only on the source length for the recorded fallback
construction fees. The envelope permits exhaustive exact-factor search
and exponential priced-corridor visits. -/
def budget (length : Nat) : Nat := max (originalEnvelope length) (processedEnvelope length)

theorem originalEnvelopeFor_le {source : Bits} {n width W : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (wide : width ≤ W)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (mono : ∀ k f d r, Monotone (fee n width k f d r)) :
    let f := (MeasuredFallbackFactorSearch.run A w).factor
    let k := RationalOriginalEdgeFamily.chooseScale A w (f : ℚ≥0)
    let D := demands A w
    let avoid := RationalOriginalEdgeFamily.light A w (f : ℚ≥0) k
    let rounds := RationalOriginalEdgeFamily.horizon A w (f : ℚ≥0) k
    MeasuredFallbackConstruction.factorBudget A w width+
      fee n width k f D.length rounds (rounds*StoredPriceOracleHistory.corridorVisitCap A D avoid) ≤
      originalEnvelopeFor fee source.length W := by
  let L := source.length
  let f := (MeasuredFallbackFactorSearch.run A w).factor
  let k := RationalOriginalEdgeFamily.chooseScale A w (f : ℚ≥0)
  let D := demands A w
  let avoid := RationalOriginalEdgeFamily.light A w (f : ℚ≥0) k
  let rounds := RationalOriginalEdgeFamily.horizon A w (f : ℚ≥0) k
  have dim : n ≤ L := (MeasuredRescaleWire.unpack_fields decoded).1
  have factor : f ≤ n := by
    dsimp only [f]
    rw [MeasuredFallbackFactorSearch.run_factor_exact]
    exact (RationalInstanceEdgeFactor.least_le_endpointCap A w).trans (RationalInstanceEdgeFactor.endpointCap_le_vertices A w)
  have scale : k ≤ L*L := MeasuredFallbackHorizonBound.scale_le A w dim factor
  have demand : D.length ≤ L*L := (demand_count A w).trans (Nat.mul_le_mul dim dim)
  have time : rounds ≤ RationalHorizonSourceBudget.budget L := MeasuredFallbackHorizonBound.original decoded factor
  have visits := visits_le A D avoid dim time
  exact Nat.add_le_add (factorBudget_le A w dim wide)
    ((originalFee_le fee (mono k f D.length rounds) (factor.trans dim) scale visits).trans
      (history_le dim wide demand time (originalFee fee L)))

private theorem ordinary_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    MeasuredFallbackConstruction.ordinaryBudget A w source.length ≤ originalEnvelope source.length := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have wide : max source.length (MeasuredFallbackParameterWidths.width n) ≤ originalWidth source.length := by
    unfold originalWidth MeasuredFallbackParameterWidths.width
    gcongr
  exact originalEnvelopeFor_le decoded wide MeasuredFallbackFamilyDispatch.originalBudget
    (fun _ _ _ _ _ _ h => ordinary_visits h)

private theorem processed_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    MeasuredFallbackConstruction.processedBudget A w source.length ≤ processedEnvelope source.length := by
  let L := source.length
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let D := demands A adjusted
  let avoid := RationalProcessedCutSupport.zeroSupport A w
  let rounds := RationalWeakFamily.edgeRounds n (RationalEdgeDecomposition.originalTotal A w)
  have dim : n ≤ L := (MeasuredRescaleWire.unpack_fields decoded).1
  have wide : MeasuredFallbackProcessedWeights.widthFor n L+4 ≤ processedWidth L := by
    unfold processedWidth MeasuredFallbackProcessedWeights.widthFor
    gcongr
  have demand : D.length ≤ L*L := (demand_count A adjusted).trans (Nat.mul_le_mul dim dim)
  have time : rounds ≤ RationalHorizonSourceBudget.budget L := MeasuredFallbackHorizonBound.processed decoded
  exact Nat.add_le_add
    (Nat.add_le_add (value_le_maxUpTo dim (fun j => MeasuredFallbackProcessedWeights.budget j L))
      (factorBudget_le A adjusted dim wide))
    ((processed_visits (visits_le A D avoid dim time)).trans (history_le dim wide demand time
      (fun n w d r => MeasuredProcessedFallbackFamily.constructionBudget n w r d (visitsBound L))))

theorem drawSource_paid (source tape : Bits) :
    (MeasuredFallbackConstruction.drawSource source tape).2 ≤ budget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [MeasuredFallbackConstruction.drawSource_invalid decoded]
    exact Nat.zero_le _
  | some fields =>
    rcases fields with ⟨n,A,w⟩
    exact (MeasuredFallbackConstruction.drawSource_paid decoded).trans
      (max_le_max (ordinary_le decoded) (processed_le decoded))

theorem processedBudget_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    MeasuredFallbackConstruction.processedBudget A w source.length ≤ budget source.length :=
  (processed_le decoded).trans (le_max_right ..)

/-- The sum of all recorded fees, including both the literal draw's
existing fees and the additional reached fallback construction. -/
theorem drawSource_total_paid (source tape : Bits) :
    let result := MeasuredFallbackConstruction.drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+budget source.length := by
  have draw := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← MeasuredFallbackConstruction.drawSource_value source tape] at draw
  exact Nat.add_le_add draw (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackSourceBudget
