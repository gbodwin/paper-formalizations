import DirectedFlowCutGap.MachineCheckedInventoryFactorSearch
import DirectedFlowCutGap.MachineCycleFirstFactor

/-! Use the same original-input fallback with the addressed candidate
inventory in both its ordinary and processed factor searches. -/
namespace DirectedFlowCutGap.MachineCheckedInventoryFallback

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MachineGraphFactorSearch (Engine)
open MachineCheckedInventoryFactorSearch (runUsing runUsing_same runUsing_setup_paid)
open MeasuredFallbackIndexedConstruction (ordinaryWithFactor processedWithFactor)

def ordinaryUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (runUsing engine A w)

def processedUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (MachineCheckedInventoryFactorSearch.runWithFlags engine A)

private theorem factor_same (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (runUsing engine A w).factor = (MachineGraphFactorSearch.runWithEngine engine A w).factor :=
  congrArg Prod.fst (runUsing_same engine A w)

private theorem ordinary_same (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinaryUsing engine A w).cuts = (MachineGraphFactorFallback.ordinaryUsing engine A w).cuts := by
  simp only [ordinaryUsing,MachineGraphFactorFallback.ordinaryUsing,ordinaryWithFactor,
    factor_same engine A w]

private theorem processed_same (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processedUsing engine A w).cuts = (MachineGraphFactorFallback.processedUsing engine A w).cuts := by
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runUsing engine A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((MachineGraphFactorSearch.runWithEngine engine A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_same engine A adjusted]

def cutsUsing (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processedUsing engine A w) (fun _ => ordinaryUsing engine A w)

theorem cuts_value (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (cutsUsing engine A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl)
    ((processed_same engine A w).trans (MachineGraphFactorFallback.processedUsing_value engine A w))
    ((ordinary_same engine A w).trans (MachineGraphFactorFallback.ordinaryUsing_value engine A w))

private def ordinaryWithCycle (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (MachineCycleFirstFactor.runUsing engine A w)

private theorem cycle_factor_same (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (MachineCycleFirstFactor.runUsing engine A w).factor = (runUsing engine A w).factor := by
  rw [MachineCycleFirstFactor.runUsing_value,factor_same engine A w,MachineGraphFactorSearch.runWithEngine_exact]

private theorem ordinaryWithCycle_cuts (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinaryWithCycle engine A w).cuts = (ordinaryUsing engine A w).cuts := by
  simp only [ordinaryWithCycle,ordinaryUsing,ordinaryWithFactor,cycle_factor_same]

private theorem ordinaryWithCycle_paid (engine : Engine) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (indexFit : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (ordinaryWithCycle engine A w).recorded ≤
      (ordinaryUsing engine A w).recorded+MachineCycleFirstFactor.budget n width := by
  have extra := MachineCycleFirstFactor.runUsing_paid engine A w indexFit fit
  simp only [ordinaryWithCycle,ordinaryUsing,ordinaryWithFactor,Result.recorded,cycle_factor_same,zero_add]
  omega

private def cutsWithCycle (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processedUsing engine A w) (fun _ => ordinaryWithCycle engine A w)

private theorem select_rel {n : ℕ} (engine : Engine) (A : Adjacency n) (w : Weights n)
    (related : Result n → Result n → Prop) (agree : ∀ x : Result n, related x x)
    (changed : related (ordinaryWithCycle engine A w) (ordinaryUsing engine A w)) :
    related (cutsWithCycle engine A w) (cutsUsing engine A w) := by
  simp only [cutsWithCycle,cutsUsing,MeasuredFallbackIndexedConstruction.select,MeasuredFallbackFamilyDispatch.select]
  split
  · exact agree _
  · split
    · exact agree _
    · cases RationalResidualGuardedEdgeFamily.singleton A w with
      | some _ => exact agree _
      | none =>
        dsimp only
        split
        · exact agree _
        · split
          · exact agree _
          · exact changed

private theorem cutsWithCycle_value (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (cutsWithCycle engine A w).cuts = RationalOriginalEdgeSampler.cuts A w := by
  exact (select_rel engine A w (fun x y => x.cuts = y.cuts) (fun _ => rfl)
    (ordinaryWithCycle_cuts engine A w)).trans (cuts_value engine A w)

private theorem cutsWithCycle_delta (engine : Engine) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (indexFit : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cutsWithCycle engine A w).recorded ≤ (cutsUsing engine A w).recorded+MachineCycleFirstFactor.budget n width :=
  select_rel engine A w (fun x y => x.recorded ≤ y.recorded+MachineCycleFirstFactor.budget n width)
    (fun _ => Nat.le_add_right _ _) (ordinaryWithCycle_paid engine A w indexFit fit)

private def fallback (engine : Engine) : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w =>
    let result := cutsWithCycle engine A w
    (result.cuts,result.recorded)

def drawSource (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork (fallback (MachineCheckedTrialGraphFallback.engine source.length)) source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ (cutsWithCycle_value _)

private def inventoryBudget {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  MachineCheckedFallbackInventory.budgetUsingFlags n (demands A w).length

theorem ordinary_paid (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinaryUsing engine A w).recorded ≤
      (MachineGraphFactorFallback.ordinaryUsing engine A w).recorded+inventoryBudget A w := by
  have setup := runUsing_setup_paid engine A w
  have trials : (runUsing engine A w).trialWork = (MachineGraphFactorSearch.runWithEngine engine A w).trialWork :=
    congrArg (fun result : ℕ × ℕ × ℕ => result.2.2) (runUsing_same engine A w)
  simp only [ordinaryUsing,MachineGraphFactorFallback.ordinaryUsing,ordinaryWithFactor,Result.recorded,zero_add]
  rw [factor_same engine A w,trials]
  unfold inventoryBudget
  omega

theorem processed_paid (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processedUsing engine A w).recorded ≤
      (MachineGraphFactorFallback.processedUsing engine A w).recorded+
      inventoryBudget A (RationalLargeBudgetEdgeFamily.processed w) := by
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let charge := (MeasuredFallbackProcessedWeights.build w).2
  let choose := runUsing engine A adjusted
  let prior := MachineGraphFactorSearch.runWithEngine engine A adjusted
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let history := fun factor : ℕ => (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero factor).2.recorded
  have adjusted_value : adjusted = RationalLargeBudgetEdgeFamily.processed w :=
    MeasuredFallbackProcessedWeights.build_value w
  rw [← adjusted_value]
  change charge+choose.setup+choose.trialWork+history choose.factor ≤
    charge+prior.setup+prior.trialWork+history prior.factor+inventoryBudget A adjusted
  have setup := runUsing_setup_paid engine A adjusted
  have shape := runUsing_same engine A adjusted
  have factor : choose.factor = prior.factor := congrArg Prod.fst shape
  have trial : choose.trialWork = prior.trialWork := congrArg (fun reached : ℕ × ℕ × ℕ => reached.2.2) shape
  rw [factor,trial]
  change choose.setup ≤ prior.setup+inventoryBudget A adjusted at setup
  omega

def budget (engine : Engine) {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  max (MachineGraphFactorFallbackWork.ordinaryBudgetUsing engine A w width+inventoryBudget A w)
    (MachineGraphFactorFallbackWork.processedBudgetUsing engine A w width+
      inventoryBudget A (RationalLargeBudgetEdgeFamily.processed w))

theorem cuts_paid (engine : Engine) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cutsUsing engine A w).recorded ≤ budget engine A w width :=
  MeasuredFallbackIndexedConstruction.select_paid A w _ _
    ((processed_paid engine A w).trans (Nat.add_le_add_right (MachineGraphFactorFallbackWork.processedUsing_paid engine A w fit) _))
    ((ordinary_paid engine A w).trans (Nat.add_le_add_right (MachineGraphFactorFallbackWork.ordinaryUsing_paid engine A w fit) _))

def sourceBudget (source : Bits) : ℕ :=
  match MeasuredRescaleWire.unpack source with
  | none => 0
  | some ⟨n,A,w⟩ => budget (MachineCheckedTrialGraphFallback.engine source.length) A w source.length+
      MachineCycleFirstFactor.budget n source.length

private theorem fallback_paid (source tape : Bits) : (drawSource source tape).2 ≤ sourceBudget source := by
  let engine := MachineCheckedTrialGraphFallback.engine source.length
  unfold sourceBudget
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
      MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,parsed,Option.map_none]
    exact Nat.zero_le _
  | some input =>
    obtain ⟨n,A,w⟩ := input
    have fields := MeasuredRescaleWire.unpack_fields parsed
    have indexFits : n.size ≤ source.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans fields.1
    have fit (e : Edge n) : StoredBounded w[e.1.val][e.2.val] source.length := fields.2 e.1 e.2
    have extra := cutsWithCycle_delta engine A w indexFits fit
    exact MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid (fallback engine) (tape := tape) parsed
      (extra.trans (Nat.add_le_add_right (cuts_paid engine A w fit) _))

theorem drawSource_paid (source tape : Bits) :
    let output := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal output.1+output.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source := by
  have original := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value source tape] at original
  exact Nat.add_le_add original (fallback_paid source tape)

end DirectedFlowCutGap.MachineCheckedInventoryFallback
