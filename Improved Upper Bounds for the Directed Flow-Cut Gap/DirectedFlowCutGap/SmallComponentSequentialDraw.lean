import DirectedFlowCutGap.WeakComponentExactFactor
import DirectedFlowCutGap.PaidClosureSequentialFairTape
import DirectedFlowCutGap.MeasuredFallbackSourceBudget

/-! Install the no-trial factor in the ordinary branch of the sequential
fallback, while preserving its short, residual and processed choices. -/
namespace DirectedFlowCutGap.SmallComponentSequentialDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackIndexedConstruction (ordinaryWithFactor)
open MeasuredFallbackFactorSearch (runWithBinarySearch runWithIndexedCoordinates runWithCoordinates runChecked)
open MeasuredFallbackSequentialMass (backend)
open WeakComponentExactFactor (sharedSmallComponents sharedSmallBudget
  sharedSmallComponents_value measuredSmallComponents_value smallComponents_value sharedSmallComponents_paid)

private theorem latest_factor_exact {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithBinarySearch A w).factor = RationalInstanceEdgeFactor.least A w :=
  (congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithBinarySearch_shape A w)).trans <|
    (congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithIndexedCoordinates_decisions A w)).trans <|
    (congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithCoordinates_shape A w)).trans <|
    MeasuredFallbackFactorSearch.runChecked_factor_exact A w

private theorem checked_factor {n k : Nat} (A : Adjacency n) (w : Weights n)
    (accepted : (sharedSmallComponents A w).1 = some k) :
    k = (runWithBinarySearch A w).factor := by
  rw [sharedSmallComponents_value,measuredSmallComponents_value,smallComponents_value] at accepted
  split at accepted
  · rw [latest_factor_exact]
    exact (Option.some.inj accepted).symm.trans (RationalInstanceEdgeFactor.leastSupported_eq A w)
  · contradiction

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let checked := sharedSmallComponents A w
  match checked.1 with
  | none =>
    let old := MeasuredFallbackBisectionConstruction.ordinary A w
    {old with factorSetup := checked.2+old.factorSetup}
  | some factor =>
    ordinaryWithFactor A w ⟨factor,0,checked.2,0⟩

theorem ordinary_cuts_eq {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (MeasuredFallbackBisectionConstruction.ordinary A w).cuts := by
  unfold ordinary
  dsimp only
  split
  · rfl
  · rename_i k h
    rw [checked_factor A w h]
    rfl

theorem ordinary_recorded_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).recorded ≤ (MeasuredFallbackBisectionConstruction.ordinary A w).recorded+
      (sharedSmallComponents A w).2 := by
  unfold ordinary
  dsimp only
  split
  · simp only [Result.recorded]
    omega
  · rename_i k h
    rw [checked_factor A w h]
    simp only [MeasuredFallbackBisectionConstruction.ordinary,ordinaryWithFactor,Result.recorded]
    omega

theorem ordinary_trialWork_eq_zero {n k : Nat} (A : Adjacency n) (w : Weights n)
    (accepted : (sharedSmallComponents A w).1 = some k) :
    (ordinary A w).trialWork = 0 := by
  simp [ordinary,accepted,ordinaryWithFactor]

private def choose {n : Nat} (A : Adjacency n) (w : Weights n)
    (residual : MeasuredFallbackResidualGuard.Result n) : Result n × Nat :=
  match residual.singleton with
  | some cut => (⟨[cut],0,0,0,0⟩,0)
  | none =>
    if residual.useResidual then (MeasuredFallbackBisectionConstruction.processed A w,0)
    else
      let large := MeasuredFallbackLargeBudgetCheck.withOriginal n residual.original
      let result := if large.1 then MeasuredFallbackBisectionConstruction.processed A w else ordinary A w
      (result,large.2)

private def priorChoice {n : Nat} (A : Adjacency n) (w : Weights n)
    (residual : MeasuredFallbackResidualGuard.Result n) : Result n × Nat :=
  MeasuredFallbackResidualDispatch.selectWithBudget A w residual
    (fun _ => MeasuredFallbackLargeBudgetCheck.withOriginal n residual.original)

private theorem choose_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (residual : MeasuredFallbackResidualGuard.Result n) :
    (choose A w residual).1.cuts = (priorChoice A w residual).1.cuts := by
  cases found : residual.singleton with
  | some cut =>
    simp only [choose,priorChoice,MeasuredFallbackResidualDispatch.selectWithBudget,found]
  | none =>
    by_cases extra : residual.useResidual = true
    · simp only [choose,priorChoice,MeasuredFallbackResidualDispatch.selectWithBudget,found,extra,ite_true]
    · by_cases large : (MeasuredFallbackLargeBudgetCheck.withOriginal n residual.original).1 = true
      · simp only [choose,priorChoice,MeasuredFallbackResidualDispatch.selectWithBudget,found,extra,large,Bool.false_eq_true,ite_false,ite_true]
      · simpa only [choose,priorChoice,MeasuredFallbackResidualDispatch.selectWithBudget,found,extra,large,Bool.false_eq_true,ite_false]
          using ordinary_cuts_eq A w

private theorem choose_paid {n : Nat} (A : Adjacency n) (w : Weights n)
    (residual : MeasuredFallbackResidualGuard.Result n) :
    (choose A w residual).1.recorded+(choose A w residual).2 ≤
      (priorChoice A w residual).1.recorded+(priorChoice A w residual).2+
      (sharedSmallComponents A w).2 := by
  cases found : residual.singleton with
  | some cut =>
    simp only [choose,priorChoice,MeasuredFallbackResidualDispatch.selectWithBudget,found]
    exact Nat.le_add_right ..
  | none =>
    by_cases extra : residual.useResidual = true
    · simp only [choose,priorChoice,MeasuredFallbackResidualDispatch.selectWithBudget,found,extra,ite_true]
      exact Nat.le_add_right ..
    · by_cases large : (MeasuredFallbackLargeBudgetCheck.withOriginal n residual.original).1 = true
      · simp only [choose,priorChoice,MeasuredFallbackResidualDispatch.selectWithBudget,found,extra,large,Bool.false_eq_true,ite_false,ite_true]
        exact Nat.le_add_right ..
      · simp only [choose,priorChoice,MeasuredFallbackResidualDispatch.selectWithBudget,found,extra,large,Bool.false_eq_true,ite_false]
        have base := ordinary_recorded_le A w
        omega

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let short := MeasuredFallbackShortMassDispatch.prepareUsing backend A w
  match short.1 with
  | some result => (result,short.2)
  | none =>
    let residual := MeasuredFallbackResidualGuard.runUsing backend A w
    let chosen := choose A w residual
    (chosen.1.cuts,short.2+residual.work+chosen.1.recorded+chosen.2)

private def priorCuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let short := MeasuredFallbackShortMassDispatch.prepareUsing backend A w
  match short.1 with
  | some result => (result,short.2)
  | none =>
    let residual := MeasuredFallbackResidualGuard.runUsing backend A w
    let chosen := priorChoice A w residual
    (chosen.1.cuts,short.2+residual.work+chosen.1.recorded+chosen.2)

theorem cuts_eq {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = (MeasuredFallbackSequentialDraw.cuts A w).1 := by
  change (cuts A w).1 = (priorCuts A w).1
  unfold cuts priorCuts
  dsimp only
  split
  · rfl
  · exact choose_value A w _

theorem cuts_work_delta {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).2 ≤ (MeasuredFallbackSequentialDraw.cuts A w).2+(sharedSmallComponents A w).2 := by
  change (cuts A w).2 ≤ (priorCuts A w).2+(sharedSmallComponents A w).2
  unfold cuts priorCuts
  dsimp only
  split
  · exact Nat.le_add_right ..
  · have base := choose_paid A w (MeasuredFallbackResidualGuard.runUsing backend A w)
    omega

def drawSource (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork cuts source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = (MeasuredFallbackSequentialDraw.drawSource source tape).1 := by
  have exactCuts {n} (A : Adjacency n) (w : Weights n) :
      (cuts A w).1 = RationalOriginalEdgeSampler.cuts A w :=
    (cuts_eq A w).trans (MeasuredFallbackBitAddressedDraw.cutsUsing_value backend A w)
  exact (MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ exactCuts).trans
    (MeasuredFallbackBitAddressedDraw.drawSourceUsing_value backend source tape).symm

def budget (length : Nat) : Nat :=
  MeasuredFallbackSequentialDraw.sourceBudget length+
    MeasuredFallbackSourceBudget.tableEnvelope length (length+1) sharedSmallBudget

theorem drawSource_paid (source tape : Bits) :
    (drawSource source tape).2 ≤ budget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
      MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_none]
    exact Nat.zero_le _
  | some fields =>
    rcases fields with ⟨n,A,w⟩
    apply MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid cuts decoded
    obtain ⟨dim,fields⟩ := MeasuredRescaleWire.unpack_fields decoded
    have fit (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
      BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
    exact (cuts_work_delta A w).trans (Nat.add_le_add
      (MeasuredFallbackSequentialDraw.cuts_source_paid decoded)
      ((sharedSmallComponents_paid A w (by omega) fit).trans
        (MeasuredFallbackSourceBudget.tableEnvelope_le dim le_rfl sharedSmallBudget)))

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+budget source.length := by
  have prior := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← MeasuredFallbackBitAddressedDraw.drawSourceUsing_value backend source tape] at prior
  change MeasuredLiteralDefaultSampler.recordedTotal (MeasuredFallbackSequentialDraw.drawSource source tape).1 ≤ _ at prior
  rw [← drawSource_value source tape] at prior
  exact Nat.add_le_add prior (drawSource_paid source tape)

open scoped ENNReal
open AddressedResidualDefaultSampler (BitFrame)
open AddressedResidualDefaultTapeBudget (tapeBudget)
open AddressedResidualDefaultReadback (decode)
open BinaryFractionalWalkOracle (graph)
open RationalEdgeThresholds (weights)
open RationalEdgeDecomposition (Good originalWeight)
open StoredCorridorCutMask (toCut)

def paidFirst (source tape : Bits) : Option (Σ _ : Nat, Option BitFrame) × Nat :=
  let early := MeasuredPaidSingletonClosure.draw source tape
  let earlyWork := MeasuredLooplessSingletonWire.recordedTotal early
  match early.1 with
  | some ⟨n,frame⟩ => (some ⟨n,some frame⟩,earlyWork)
  | none =>
    let rest := drawSource source tape
    (rest.1.1.map (fun ⟨n,run⟩ => ⟨n,run.frame⟩),
      earlyWork+MeasuredLiteralDefaultSampler.recordedTotal rest.1+rest.2)

theorem paidFirst_value (source tape : Bits) :
    (paidFirst source tape).1 = (MeasuredPaidClosureSequentialDraw.draw source tape).1 := by
  cases selected : (MeasuredPaidSingletonClosure.draw source tape).1 with
  | some frame =>
    obtain ⟨n,f⟩ := frame
    simp only [paidFirst,MeasuredPaidClosureSequentialDraw.draw,selected]
  | none =>
    simp only [paidFirst,MeasuredPaidClosureSequentialDraw.draw,selected,drawSource_value]
    rfl

def paidFirstBudget (length : Nat) : Nat :=
  MeasuredPaidSingletonClosure.sourceBudget length+(MeasuredGuardedAlignedDraw.sourceBudget length+budget length)

theorem paidFirst_paid (source tape : Bits) : (paidFirst source tape).2 ≤ paidFirstBudget source.length := by
  have early := MeasuredPaidSingletonClosure.draw_paid source tape
  have rest := drawSource_total_paid source tape
  cases selected : (MeasuredPaidSingletonClosure.draw source tape).1 with
  | some frame =>
    obtain ⟨n,f⟩ := frame
    simp only [paidFirst,selected,paidFirstBudget]
    exact early.trans (Nat.le_add_right ..)
  | none =>
    simp only [paidFirst,selected,paidFirstBudget]
    rw [Nat.add_assoc]
    exact Nat.add_le_add early rest

theorem paidFirst_enough {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (enough : tapeBudget source.length ≤ tape.length) :
    ∃ output X mask used, (paidFirst source tape).1 = some ⟨n,some output⟩ ∧
      MeasuredCorridorMaskOutput.read n output.bits = some mask ∧ toCut mask = X ∧ Good A w X ∧
      output.remaining = (tape.drop used,used) ∧ used ≤ tapeBudget source.length := by
  rw [paidFirst_value]
  exact PaidClosureSequentialFairTape.draw_enough decoded enough

noncomputable def literalLaw (n : Nat) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape (tapeBudget source.length)).map fun tape => decode n (paidFirst source tape).1

theorem literalLaw_eq (n : Nat) (source : Bits) :
    literalLaw n source = PaidClosureSequentialFairTape.literalLaw n source := by
  simp only [literalLaw,PaidClosureSequentialFairTape.literalLaw,paidFirst_value]

theorem literalLaw_spec {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let p := literalLaw n source
    p none = 0 ∧ (∀ X, some X ∈ p.support → Good A w X) ∧
      ∀ e, FiniteAmplification.probability p (fun out => out.elim False (fun X => e ∈ X)) ≤
        16*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  rw [literalLaw_eq]
  exact PaidClosureSequentialFairTape.literalLaw_spec decoded

end DirectedFlowCutGap.SmallComponentSequentialDraw
