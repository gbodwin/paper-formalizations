import DirectedFlowCutGap.MachineGraphFactorFallback

/-! Bound the fallback work while retaining the reached exact-factor
inventory and the earlier history-construction budget. -/
namespace DirectedFlowCutGap.MachineGraphFactorFallbackWork

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open RationalInstanceEdgeFactor (supportDimension)
open MeasuredFallbackFactorSearch (runWithIndexedCoordinates)
open MachineGraphFactorSearch (Engine terminal)
open MachineGraphFactorFallback (factor_matches_indexed)

private def extra (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  MeasuredFactorBisectionControl.searchBudget n+AddressedBisectionScheduler.searchWordsBudget width+
    MachineGraphFactorSearch.trialBudgetUsing engine A w width (supportDimension A w).size

private theorem setup_extra (engine : Engine) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (dimension : n ≤ width)
    (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (MachineGraphFactorSearch.runWithEngine engine A w).setup ≤ (runWithIndexedCoordinates A w).setup+
      (MeasuredFactorBisectionControl.searchBudget n+AddressedBisectionScheduler.searchWordsBudget width) := by
  have fresh := MachineGraphFactorSearch.runWithEngine_setup_paid engine A w positive dimension
    (Nat.le_refl (supportDimension A w).size) fields
  have old := MeasuredFallbackFactorSearch.runWithBinarySearch_setup_paid A w
  exact fresh.trans ((Nat.add_le_add_right old _).trans_eq (Nat.add_assoc ..))

def ordinaryBudgetUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  MeasuredFallbackIndexedConstruction.ordinaryBudget A w width+
    extra engine A w (MeasuredFallbackBinaryConstruction.ordinaryWidth n width)

theorem ordinaryUsing_paid (engine : Engine) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (MachineGraphFactorFallback.ordinaryUsing engine A w).recorded ≤ ordinaryBudgetUsing engine A w width := by
  let bound := MeasuredFallbackBinaryConstruction.ordinaryWidth n width
  have positive : 1 ≤ bound :=
    (show 1 ≤ MeasuredFallbackBinaryHistory.controlWidth n by unfold MeasuredFallbackBinaryHistory.controlWidth; omega).trans
      (le_max_right ..)
  have dimension : n ≤ bound := (le_max_right width n).trans (le_max_left ..)
  have fields (e : Edge n) : StoredBounded w[e.1.val][e.2.val] bound :=
    BinaryFractionalWalkBounds.stored_mono (fit e) ((le_max_left width n).trans (le_max_left ..))
  have trial := MachineGraphFactorSearch.runWithEngine_trial_paid engine A w positive dimension
    (Nat.le_refl (supportDimension A w).size) fields
  have setup := setup_extra engine A w positive dimension fields
  have prior := MeasuredFallbackIndexedConstruction.ordinary_paid A w fit
  simp only [MachineGraphFactorFallback.ordinaryUsing,MeasuredFallbackIndexedConstruction.ordinary,
    MeasuredFallbackIndexedConstruction.ordinaryWithFactor,Result.recorded,factor_matches_indexed engine,Nat.zero_add] at prior ⊢
  unfold ordinaryBudgetUsing extra
  change _ + _ + _ ≤ MeasuredFallbackIndexedConstruction.ordinaryBudget A w width+
    (MeasuredFactorBisectionControl.searchBudget n+AddressedBisectionScheduler.searchWordsBudget bound+
      MachineGraphFactorSearch.trialBudgetUsing engine A w bound (supportDimension A w).size)
  omega

def processedBudgetUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  MeasuredFallbackIndexedConstruction.processedBudget A w width+
    extra engine A (RationalLargeBudgetEdgeFamily.processed w) (MeasuredFallbackCheckedConstruction.processedWidth n width)

set_option maxHeartbeats 800000 in
theorem processedUsing_paid (engine : Engine) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (MachineGraphFactorFallback.processedUsing engine A w).recorded ≤ processedBudgetUsing engine A w width := by
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let bound := MeasuredFallbackCheckedConstruction.processedWidth n width
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let reached := MachineGraphFactorSearch.runWithEngine engine A adjusted
  let prior := runWithIndexedCoordinates A adjusted
  let fee := (MeasuredFallbackProcessedWeights.build w).2
  have lower : 2*n+2 ≤ bound := (le_max_left (2*n+2) width).trans (Nat.le_add_right ..)
  have positive : 1 ≤ bound := (by omega : 1 ≤ 2*n+2).trans lower
  have dimension : n ≤ bound := (by omega : n ≤ 2*n+2).trans lower
  have fields := (MeasuredFallbackProcessedWeights.build_paid w fit).1
  rw [MeasuredFallbackProcessedWeights.build_value] at fields
  have trial : reached.trialWork ≤ MachineGraphFactorSearch.trialBudgetUsing engine A adjusted bound (supportDimension A adjusted).size :=
    MachineGraphFactorSearch.runWithEngine_trial_paid engine A adjusted positive dimension (Nat.le_refl _) fields
  have setup : reached.setup ≤ prior.setup+
      (MeasuredFactorBisectionControl.searchBudget n+AddressedBisectionScheduler.searchWordsBudget bound) :=
    setup_extra engine A adjusted positive dimension fields
  have factor : reached.factor = prior.factor := factor_matches_indexed engine A adjusted
  have baseline := MeasuredFallbackIndexedConstruction.processed_paid A w fit
  simp only [MachineGraphFactorFallback.processedUsing,MeasuredFallbackIndexedConstruction.processed,
    MeasuredFallbackIndexedConstruction.processedWithFactor,Result.recorded,
    MeasuredFallbackProcessedWeights.build_value] at baseline ⊢
  change fee+reached.setup+reached.trialWork+
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (reached.factor : ℚ≥0)).2.recorded ≤ _
  change fee+prior.setup+prior.trialWork+
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (prior.factor : ℚ≥0)).2.recorded ≤ _ at baseline
  rw [factor]
  change _ ≤ MeasuredFallbackIndexedConstruction.processedBudget A w width+
    (MeasuredFactorBisectionControl.searchBudget n+AddressedBisectionScheduler.searchWordsBudget bound+
      MachineGraphFactorSearch.trialBudgetUsing engine A adjusted bound (supportDimension A adjusted).size)
  omega

def budgetUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  max (ordinaryBudgetUsing engine A w width) (processedBudgetUsing engine A w width)

theorem cutsUsing_paid (engine : Engine) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (MachineGraphFactorFallback.cutsUsing engine A w).recorded ≤ budgetUsing engine A w width :=
  MeasuredFallbackIndexedConstruction.select_paid A w _ _ (processedUsing_paid engine A w fit) (ordinaryUsing_paid engine A w fit)

theorem drawSourceUsing_paid (engine : Engine) {n : ℕ} {A : Adjacency n} {w : Weights n} {source : Bits} (tape : Bits)
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (MachineGraphFactorFallback.drawSourceUsing engine source tape).2 ≤ budgetUsing engine A w source.length := by
  let fallback : MeasuredGuardedAlignedDraw.Fallback :=
    fun A w => let built := MachineGraphFactorFallback.cutsUsing engine A w; (built.cuts,built.recorded)
  exact MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid fallback (tape := tape) parsed
    (cutsUsing_paid engine A w (fun e => (MeasuredRescaleWire.unpack_fields parsed).2 e.1 e.2))

def sourceBudgetUsing (engine : Engine) (source : Bits) : ℕ :=
  match MeasuredRescaleWire.unpack source with
  | none => 0
  | some ⟨_,A,w⟩ => budgetUsing engine A w source.length

theorem drawSourceUsing_paid_all (engine : Engine) (source tape : Bits) :
    (MachineGraphFactorFallback.drawSourceUsing engine source tape).2 ≤ sourceBudgetUsing engine source := by
  unfold sourceBudgetUsing
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [MachineGraphFactorFallback.drawSourceUsing,MeasuredGuardedAlignedDraw.drawSourceWithWork,
      MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,parsed,Option.map_none]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    exact drawSourceUsing_paid engine tape parsed

theorem drawSourceUsing_total_paid (engine : Engine) (source tape : Bits) :
    let result := MachineGraphFactorFallback.drawSourceUsing engine source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudgetUsing engine source := by
  have previous := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← MachineGraphFactorFallback.drawSourceUsing_value engine source tape] at previous
  exact Nat.add_le_add previous (drawSourceUsing_paid_all engine source tape)

abbrev ordinaryBudget {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) :=
  ordinaryBudgetUsing terminal A w width
abbrev processedBudget {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) :=
  processedBudgetUsing terminal A w width
abbrev budget {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) := budgetUsing terminal A w width
abbrev sourceBudget (source : Bits) := sourceBudgetUsing terminal source

theorem ordinary_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (MachineGraphFactorFallback.ordinary A w).recorded ≤ ordinaryBudget A w width :=
  ordinaryUsing_paid terminal A w fit

theorem processed_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (MachineGraphFactorFallback.processed A w).recorded ≤ processedBudget A w width :=
  processedUsing_paid terminal A w fit

theorem cuts_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (MachineGraphFactorFallback.cuts A w).recorded ≤ budget A w width :=
  cutsUsing_paid terminal A w fit

theorem drawSource_paid {n : ℕ} {A : Adjacency n} {w : Weights n} {source : Bits} (tape : Bits)
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (MachineGraphFactorFallback.drawSource source tape).2 ≤ budget A w source.length :=
  drawSourceUsing_paid terminal tape parsed

theorem drawSource_paid_all (source tape : Bits) :
    (MachineGraphFactorFallback.drawSource source tape).2 ≤ sourceBudget source :=
  drawSourceUsing_paid_all terminal source tape

theorem drawSource_total_paid (source tape : Bits) :
    let result := MachineGraphFactorFallback.drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source :=
  drawSourceUsing_total_paid terminal source tape

end DirectedFlowCutGap.MachineGraphFactorFallbackWork
