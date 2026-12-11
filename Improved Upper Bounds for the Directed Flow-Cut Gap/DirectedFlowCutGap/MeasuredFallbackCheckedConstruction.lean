import DirectedFlowCutGap.MeasuredFallbackBinaryConstruction
import DirectedFlowCutGap.MeasuredFallbackCheckedSupport

/-! Use one checked support table for both exact-factor branches. The
processed history shares the zero arcs from that table. -/
namespace DirectedFlowCutGap.MeasuredFallbackCheckedConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackFactorSearch (runChecked checkedSupportBudget)
open MeasuredFallbackBinaryConstruction (ordinaryWidth)

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let factor := runChecked A w
  let history := MeasuredFallbackBinaryHistory.original A w factor.factor
  ⟨history.1.cuts,0,factor.setup,factor.trialWork,history.2.recorded⟩

theorem ordinary_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  simp only [ordinary,MeasuredFallbackBinaryHistory.original_value,MeasuredFallbackFactorSearch.runChecked_factor_exact,
    RationalDerivedEdgeFamily.family,RationalDerivedEdgeFamily.factor]

def processed {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let adjusted := MeasuredFallbackProcessedWeights.build w
  let support := MeasuredFallbackCheckedSupport.build A adjusted.1
  let factor := MeasuredFallbackFactorSearch.runCheckedWith A adjusted.1 support
  let measured := MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted.1 support.zero (factor.factor : ℚ≥0)
  ⟨measured.1.cuts,adjusted.2,factor.setup,factor.trialWork,measured.2.recorded⟩

theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).cuts = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  rw [← MeasuredFallbackConstruction.processed_value]
  simp only [processed,MeasuredFallbackConstruction.processed,MeasuredFallbackCheckedSupport.build_zero]
  change (MeasuredProcessedFallbackFamily.buildWithSupport A w _ _
      ((runChecked A (MeasuredFallbackProcessedWeights.build w).1).factor : ℚ≥0)).1.cuts = _
  have same : (runChecked A (MeasuredFallbackProcessedWeights.build w).1).factor =
      (MeasuredFallbackFactorSearch.run A (MeasuredFallbackProcessedWeights.build w).1).factor := congrArg Prod.fst
    (MeasuredFallbackFactorSearch.runChecked_shape A (MeasuredFallbackProcessedWeights.build w).1)
  rw [same]
  rfl

private theorem factor_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (dim : n ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let reached := runChecked A w
    reached.setup+reached.trialWork ≤ MeasuredFallbackConstruction.factorBudget A w width+checkedSupportBudget n width := by
  have access : n.size ≤ width := (Nat.size_le.mpr n.lt_two_pow_self).trans dim
  have setup := (MeasuredFallbackFactorSearch.runChecked_setup_paid A w access fit).trans
    (MeasuredFallbackFactorSearch.checkedSetupBudget_le n width (RationalEdgeThresholds.demands A w).length)
  have trials := MeasuredFallbackFactorSearch.runChecked_trialWork_paid A w positive
    (dim.trans width.lt_two_pow_self.le) fit
  unfold MeasuredFallbackConstruction.factorBudget
  exact (Nat.add_le_add setup trials).trans_eq (by ac_rfl)

def ordinaryBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  MeasuredFallbackBinaryConstruction.ordinaryBudget A w inputWidth+
    checkedSupportBudget n (ordinaryWidth n inputWidth)

theorem ordinary_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    (ordinary A w).recorded ≤ ordinaryBudget A w inputWidth := by
  let reached := runChecked A w
  let width := ordinaryWidth n inputWidth
  have factorSmall : reached.factor ≤ n := by
    dsimp only [reached]
    rw [MeasuredFallbackFactorSearch.runChecked_factor_exact]
    exact (RationalInstanceEdgeFactor.least_le_endpointCap A w).trans
      (RationalInstanceEdgeFactor.endpointCap_le_vertices A w)
  have positive : 1 ≤ width := (show 1 ≤ MeasuredFallbackBinaryHistory.controlWidth n by
    unfold MeasuredFallbackBinaryHistory.controlWidth; omega).trans (le_max_right ..)
  have dim : n ≤ width := (le_max_right inputWidth n).trans (le_max_left ..)
  have fields (e : Edge n) : StoredBounded w[e.1.val][e.2.val] width :=
    BinaryFractionalWalkBounds.stored_mono (fit e) ((le_max_left inputWidth n).trans (le_max_left ..))
  have prepared := MeasuredFallbackBinaryHistory.original_width_paid A w reached.factor factorSmall
    (inputWidth := max inputWidth n) (fun e => BinaryFractionalWalkBounds.stored_mono (fit e) (le_max_left ..))
  have same : (runChecked A w).factor = (MeasuredFallbackFactorSearch.run A w).factor :=
    congrArg Prod.fst (MeasuredFallbackFactorSearch.runChecked_shape A w)
  rw [same] at prepared
  unfold ordinaryBudget MeasuredFallbackBinaryConstruction.ordinaryBudget
  have joined := Nat.add_le_add (factor_paid A w positive dim fields) prepared
  simp only [ordinary,Result.recorded,Nat.zero_add,reached,width,ordinaryWidth] at *
  rw [same]
  exact joined.trans_eq (by ac_rfl)

def processedWidth (n inputWidth : Nat) : Nat := MeasuredFallbackProcessedWeights.widthFor n inputWidth+4

def processedBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  MeasuredFallbackConstruction.processedBudget A w inputWidth+
    checkedSupportBudget n (processedWidth n inputWidth)

theorem processed_paid {n inputWidth : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] inputWidth) :
    (processed A w).recorded ≤ processedBudget A w inputWidth := by
  let adjusted := RationalLargeBudgetEdgeFamily.processed w
  let width := processedWidth n inputWidth
  let factor := runChecked A adjusted
  have sameSupport : (MeasuredFallbackCheckedSupport.build A adjusted).zero = RationalProcessedCutSupport.zeroSupport A w := by
    rw [MeasuredFallbackCheckedSupport.build_zero,MeasuredFallbackSupport.build_zero]
    simp only [adjusted,RationalLargeBudgetEdgeFamily.processed_originalWeight,RationalProcessedCutSupport.zeroSupport]
  have clock : 2*n+1 ≤ width := (show 2*n+1 ≤ 2*n+2 by omega).trans
    ((le_max_left (2*n+2) inputWidth).trans (Nat.le_add_right ..))
  have positive : 1 ≤ width := (show 1 ≤ 2*n+1 by omega).trans clock
  have original (e : Edge n) : StoredBounded w[e.1.val][e.2.val] width :=
    BinaryFractionalWalkBounds.stored_mono (fit e) ((le_max_right (2*n+2) inputWidth).trans (Nat.le_add_right ..))
  obtain ⟨fields,preparation⟩ := MeasuredFallbackProcessedWeights.build_paid w fit
  rw [MeasuredFallbackProcessedWeights.build_value] at fields
  have factorSmall : factor.factor ≤ n := by
    dsimp only [factor]
    rw [MeasuredFallbackFactorSearch.runChecked_factor_exact]
    exact (RationalInstanceEdgeFactor.least_le_endpointCap A adjusted).trans
      (RationalInstanceEdgeFactor.endpointCap_le_vertices A adjusted)
  obtain ⟨cutoff,rate,step⟩ := MeasuredFallbackParameterWidths.processed factorSmall
  have family := MeasuredProcessedFallbackFamily.build_recorded_paid A w (factor.factor : ℚ≥0) positive original fields
    (BinaryFractionalWalkBounds.stored_mono cutoff clock) (BinaryFractionalWalkBounds.stored_mono rate clock)
    (BinaryFractionalWalkBounds.stored_mono step clock)
  have leastWork := factor_paid A adjusted positive ((show n ≤ 2*n+1 by omega).trans clock) fields
  simp only [processed,Result.recorded,MeasuredFallbackProcessedWeights.build_value]
  change (MeasuredFallbackProcessedWeights.build w).2+factor.setup+factor.trialWork+
    (MeasuredProcessedFallbackFamily.buildWithSupport A w adjusted (MeasuredFallbackCheckedSupport.build A adjusted).zero
      (factor.factor : ℚ≥0)).2.recorded ≤ _
  rw [sameSupport,Nat.add_assoc (MeasuredFallbackProcessedWeights.build w).2]
  exact (Nat.add_le_add (Nat.add_le_add preparation leastWork) family).trans_eq (by
    simp only [processedBudget,MeasuredFallbackConstruction.processedBudget,processedWidth,width,adjusted]
    ac_rfl)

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

theorem drawSource_paid {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (drawSource source tape).2 ≤ budget A w source.length :=
  MeasuredGuardedAlignedDraw.drawSourceWithWork_onDecoded_paid fallback decoded (cuts_paid A w
    (fun e => (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2))

end DirectedFlowCutGap.MeasuredFallbackCheckedConstruction
