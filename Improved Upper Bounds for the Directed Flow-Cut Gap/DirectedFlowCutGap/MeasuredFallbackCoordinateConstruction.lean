import DirectedFlowCutGap.MeasuredFallbackCheckedSourceBudget
import DirectedFlowCutGap.MeasuredFallbackCoordinates

/-! Build the reached bisection's coordinate vector once and reuse it
in both literal fallback branches. -/
namespace DirectedFlowCutGap.MeasuredFallbackCoordinateConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackFactorSearch (runChecked runWithCoordinates runWithCoordinates_shape runWithCoordinates_setup_delta)
open MeasuredFallbackBinaryConstruction (ordinaryWidth)
open MeasuredFallbackCheckedConstruction (processedWidth)
open MeasuredFallbackSourceBudget (tableEnvelope tableEnvelope_le)

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let factor := runWithCoordinates A w
  let history := MeasuredFallbackBinaryHistory.original A w factor.factor
  ⟨history.1.cuts,0,factor.setup,factor.trialWork,history.2.recorded⟩

private theorem factor_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithCoordinates A w).factor = (runChecked A w).factor :=
  congrArg Prod.fst (runWithCoordinates_shape A w)

private theorem factor_trialWork {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithCoordinates A w).trialWork = (runChecked A w).trialWork :=
  congrArg (fun (t : Nat × Nat × Nat) => t.2.2) (runWithCoordinates_shape A w)

theorem ordinary_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackCheckedConstruction.ordinary_value]
  simp only [ordinary,MeasuredFallbackCheckedConstruction.ordinary,factor_value]

def processed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let adjusted := MeasuredFallbackProcessedWeights.build w
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A adjusted.1
  let factor := MeasuredFallbackFactorSearch.runWithCoordinateFlags A adjusted.1 stored.1 stored.2
    (MeasuredFallbackCheckedSupport.flags_value A adjusted.1)
  let history := MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted.1 stored.1.zero (factor.factor : ℚ≥0)
  ⟨history.1.cuts,adjusted.2,factor.setup,factor.trialWork,history.2.recorded⟩

theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackCheckedConstruction.processed_value]
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runWithCoordinates A adjusted).factor : ℚ≥0)).1.cuts =
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero
      ((runChecked A adjusted).factor : ℚ≥0)).1.cuts
  rw [factor_value]

private theorem regroup {preparation first second trials history allowance : Nat} (h : first ≤ second+allowance) :
    preparation+first+trials+history ≤ preparation+second+trials+history+allowance := by omega

def ordinaryBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  MeasuredFallbackCheckedConstruction.ordinaryBudget A w inputWidth+
    MeasuredFallbackCoordinates.budget n (ordinaryWidth n inputWidth)

theorem ordinary_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    (ordinary A w).recorded ≤ ordinaryBudget A w inputWidth := by
  have dim : n.size ≤ ordinaryWidth n inputWidth := ((Nat.size_le.mpr n.lt_two_pow_self).trans
    (le_max_right inputWidth n)).trans (le_max_left ..)
  have derived : (ordinary A w).recorded ≤ (MeasuredFallbackCheckedConstruction.ordinary A w).recorded+
      MeasuredFallbackCoordinates.budget n (ordinaryWidth n inputWidth) := by
    simp only [ordinary,MeasuredFallbackCheckedConstruction.ordinary,Result.recorded,factor_value,factor_trialWork]
    exact regroup (runWithCoordinates_setup_delta A w dim)
  exact derived.trans (Nat.add_le_add_right (MeasuredFallbackCheckedConstruction.ordinary_paid A w fit) _)

def processedBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  MeasuredFallbackCheckedConstruction.processedBudget A w inputWidth+
    MeasuredFallbackCoordinates.budget n (processedWidth n inputWidth)

theorem processed_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    (processed A w).recorded ≤ processedBudget A w inputWidth := by
  let adjusted := (MeasuredFallbackProcessedWeights.build w).1
  let zero := (MeasuredFallbackCheckedSupport.build A adjusted).zero
  let new := runWithCoordinates A adjusted
  let old := runChecked A adjusted
  let read := (MeasuredFallbackProcessedWeights.build w).2
  let allowance := MeasuredFallbackCoordinates.budget n (processedWidth n inputWidth)
  have dim : n.size ≤ processedWidth n inputWidth := (Nat.size_le.mpr n.lt_two_pow_self).trans
    ((show n ≤ 2*n+2 by omega).trans ((le_max_left (2*n+2) inputWidth).trans (Nat.le_add_right ..)))
  have derived : (processed A w).recorded ≤ (MeasuredFallbackCheckedConstruction.processed A w).recorded+allowance := by
    change read+new.setup+new.trialWork+
        (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (new.factor : ℚ≥0)).2.recorded ≤
      read+old.setup+old.trialWork+
        (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted zero (old.factor : ℚ≥0)).2.recorded+allowance
    have points : new.factor=old.factor := factor_value A adjusted
    have trials : new.trialWork=old.trialWork := factor_trialWork A adjusted
    rw [points,trials]
    exact regroup (runWithCoordinates_setup_delta A adjusted dim)
  exact derived.trans (Nat.add_le_add_right (MeasuredFallbackCheckedConstruction.processed_paid A w fit) _)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackFamilyDispatch.select A w (fun C => ⟨C,0,0,0,0⟩)
    (fun _ => processed A w) (fun _ => ordinary A w)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl) (processed_value A w) (ordinary_value A w)

def budget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  max (ordinaryBudget A w width) (processedBudget A w width)

theorem cuts_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).recorded ≤ budget A w width := by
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
  fun A w => let result := cuts A w; (result.cuts,result.recorded)

def drawSource (source tape : Bits) :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork fallback source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = MeasuredGuardedAlignedDraw.drawSource source tape :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_value _ _ _ cuts_value

theorem drawSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSource source tape).2=0 := by
  simp only [drawSource,MeasuredGuardedAlignedDraw.drawSourceWithWork,
    MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,invalid,Option.map_none]

private def coordWidth (L : Nat) : Nat :=
  max (ordinaryWidth L L) (processedWidth L L)

def sourceBudget (L : Nat) : Nat :=
  MeasuredFallbackCheckedSourceBudget.budget L+tableEnvelope L (coordWidth L) MeasuredFallbackCoordinates.budget

private theorem typed_budget_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    budget A w source.length ≤ sourceBudget source.length := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have ordinaryWidthLe : ordinaryWidth n source.length ≤ coordWidth source.length :=
    (MeasuredFallbackBinarySourceBudget.ordinaryWidth_mono dim).trans (le_max_left ..)
  have threshold := Nat.add_le_add_right (Nat.mul_le_mul_left 2 dim) 2
  have processedWidthLe : processedWidth n source.length ≤ coordWidth source.length :=
    (Nat.add_le_add_right (max_le_max threshold le_rfl) 4).trans (le_max_right ..)
  have old := MeasuredFallbackCheckedSourceBudget.decoded_paid decoded
  have ordinary := Nat.add_le_add ((show MeasuredFallbackCheckedConstruction.ordinaryBudget A w source.length ≤
    MeasuredFallbackCheckedConstruction.budget A w source.length from le_max_left ..).trans old)
    (tableEnvelope_le dim ordinaryWidthLe MeasuredFallbackCoordinates.budget)
  have processed := Nat.add_le_add ((show MeasuredFallbackCheckedConstruction.processedBudget A w source.length ≤
    MeasuredFallbackCheckedConstruction.budget A w source.length from le_max_right ..).trans old)
    (tableEnvelope_le dim processedWidthLe MeasuredFallbackCoordinates.budget)
  exact max_le ordinary processed

theorem drawSource_paid (source tape : Bits) :
    (drawSource source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [drawSource_invalid decoded]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    have paid := MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid fallback (tape := tape) decoded (cuts_paid A w
      (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))
    exact paid.trans (typed_budget_le decoded)

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← drawSource_value source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackCoordinateConstruction
