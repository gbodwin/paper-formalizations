import DirectedFlowCutGap.MeasuredFallbackRawFactorConstruction

/-! Preserve the stored cap word through both exact graph fallback paths. -/
namespace DirectedFlowCutGap.MeasuredFallbackStoredCapConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackIndexedConstruction (ordinaryWithFactor processedWithFactor)
open MeasuredRawFactorSearch (Oracle runWithOracle runWithStoredCap runWithStoredCapFlags storedCapBudget)
open MeasuredFallbackRawFactorConstruction (ordinaryWithOracle processedWithOracle)

def ordinary (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  ordinaryWithFactor A w (runWithStoredCap oracle A w)

def processed (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  processedWithFactor A w (runWithStoredCapFlags oracle A)

private theorem same (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let raw := runWithStoredCap oracle A w
    let numeric := runWithOracle oracle A w
    raw.factor = numeric.factor ∧ raw.trialWork = numeric.trialWork := by
  have shape := MeasuredRawFactorSearch.runWithStoredCap_shape oracle A w
  exact ⟨congrArg Prod.fst shape,congrArg (fun counts : ℕ × ℕ × ℕ => counts.2.2) shape⟩

theorem ordinary_value (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinary oracle A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackRawFactorConstruction.ordinaryWithOracle_value oracle A w]
  simp only [ordinary,ordinaryWithOracle,ordinaryWithFactor,(same oracle A w).1]

theorem processed_value (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processed oracle A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackRawFactorConstruction.processedWithOracle_value oracle A w]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithStoredCap oracle A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithOracle oracle A adjusted).factor : ℚ≥0)).1.cuts
  rw [(same oracle A adjusted).1]

theorem ordinary_delta (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (ordinary oracle A w).recorded ≤ (ordinaryWithOracle oracle A w).recorded+storedCapBudget n := by
  have paid := MeasuredRawFactorSearch.runWithStoredCap_setup_paid oracle A w
  simp only [ordinary,ordinaryWithOracle,ordinaryWithFactor,Result.recorded,
    (same oracle A w).1,(same oracle A w).2,Nat.zero_add]
  omega

theorem processed_delta (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (processed oracle A w).recorded ≤ (processedWithOracle oracle A w).recorded+storedCapBudget n := by
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let prep := (MeasuredFallbackProcessedWeights.build w).2
  let raw := runWithStoredCap oracle A adjusted
  let prior := runWithOracle oracle A adjusted
  change prep+raw.setup+raw.trialWork+
      (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (raw.factor : ℚ≥0)).2.recorded ≤
    prep+prior.setup+prior.trialWork+
      (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (prior.factor : ℚ≥0)).2.recorded+
      storedCapBudget n
  have fields : raw.factor = prior.factor ∧ raw.trialWork = prior.trialWork := same oracle A adjusted
  have paid : raw.setup ≤ prior.setup+storedCapBudget n :=
    MeasuredRawFactorSearch.runWithStoredCap_setup_paid oracle A adjusted
  rw [fields.1,fields.2]
  omega

def cuts (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackIndexedConstruction.select A w (fun _ => processed oracle A w) (fun _ => ordinary oracle A w)

theorem cuts_value (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (cuts oracle A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl)
    (processed_value oracle A w) (ordinary_value oracle A w)

def budget {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  MeasuredFallbackRawFactorConstruction.budget A w width+storedCapBudget n

attribute [local irreducible] ordinary processed ordinaryWithOracle processedWithOracle

theorem cuts_paid (oracle : Oracle) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts oracle A w).recorded ≤ budget A w width := by
  have ordinaryPaid := (ordinary_delta oracle A w).trans (Nat.add_le_add_right
    (MeasuredFallbackRawFactorConstruction.ordinaryWithOracle_paid oracle A w fit) _)
  have processedPaid := (processed_delta oracle A w).trans (Nat.add_le_add_right
    (MeasuredFallbackRawFactorConstruction.processedWithOracle_paid oracle A w fit) _)
  have paid := MeasuredFallbackIndexedConstruction.select_paid A w (fun _ => processed oracle A w)
    (fun _ => ordinary oracle A w) processedPaid ordinaryPaid
  simpa only [cuts,budget,MeasuredFallbackRawFactorConstruction.budget,MeasuredFallbackIndexedConstruction.budget,
    max_add_add_right,Nat.mul_max_mul_left] using paid

private def fallback (oracle : Oracle) : MeasuredGuardedAlignedDraw.Fallback :=
  fun A w => let result := cuts oracle A w; (result.cuts,result.recorded)

def drawSource (oracle : Oracle) (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork (fallback oracle) source tape

theorem drawSource_value (oracle : Oracle) (source tape : Bits) :
    (drawSource oracle source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ (cuts_value oracle)

def sourceBudget (length : ℕ) : ℕ :=
  MeasuredFallbackRawFactorConstruction.sourceBudget length+storedCapBudget length

theorem drawSource_paid (oracle : Oracle) (source tape : Bits) :
    (drawSource oracle source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
      MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_none]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    have fields := MeasuredRescaleWire.unpack_fields decoded
    have paid := MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid (fallback oracle) (tape := tape)
      decoded (cuts_paid oracle A w (fun e => fields.2 e.1 e.2))
    exact paid.trans (Nat.add_le_add (MeasuredFallbackRawFactorConstruction.budget_le decoded)
      (MeasuredRawFactorSearch.storedCapBudget_mono fields.1))

theorem drawSource_total_paid (oracle : Oracle) (source tape : Bits) :
    let result := drawSource oracle source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value oracle source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid oracle source tape)

end DirectedFlowCutGap.MeasuredFallbackStoredCapConstruction
