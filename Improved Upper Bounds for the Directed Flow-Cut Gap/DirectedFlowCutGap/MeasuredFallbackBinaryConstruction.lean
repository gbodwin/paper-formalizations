import DirectedFlowCutGap.MeasuredFallbackBinaryHistory
import DirectedFlowCutGap.MeasuredFallbackConstruction

/-! Pass binary branch controls and indexed exclusion checks through the
literal exact-factor fallback. -/
namespace DirectedFlowCutGap.MeasuredFallbackBinaryConstruction

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackConstruction (Result)
open MeasuredFallbackBinaryHistory (controlWidth)
open RationalOriginalEdgeFamily (chooseScale horizon light)

def ordinary {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let factor := MeasuredFallbackFactorSearch.run A w
  let history := MeasuredFallbackBinaryHistory.original A w factor.factor
  ⟨history.1.cuts,0,factor.setup,factor.trialWork,history.2.recorded⟩

theorem ordinary_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (ordinary A w).cuts = (RationalDerivedEdgeFamily.family A w).cuts := by
  simp only [ordinary,MeasuredFallbackBinaryHistory.original_value,MeasuredFallbackFactorSearch.run_factor_exact,
    RationalDerivedEdgeFamily.family,RationalDerivedEdgeFamily.factor]

def ordinaryWidth (n inputWidth : Nat) : Nat := max (max inputWidth n) (controlWidth n)

def ordinaryBudget {n : Nat} (A : Adjacency n) (w : Weights n) (inputWidth : Nat) : Nat :=
  let width := ordinaryWidth n inputWidth
  let factor := (MeasuredFallbackFactorSearch.run A w).factor
  let k := chooseScale A w (factor : ℚ≥0)
  let D := demands A w
  let rounds := horizon A w (factor : ℚ≥0) k
  let visits := rounds*StoredPriceOracleHistory.corridorVisitCap A D (light A w (factor : ℚ≥0) k)
  MeasuredFallbackConstruction.factorBudget A w width+
    MeasuredFallbackBinaryHistory.originalBudget n width k factor D.length rounds visits

theorem ordinary_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (ordinary A w).recorded ≤ ordinaryBudget A w width := by
  let factor := MeasuredFallbackFactorSearch.run A w
  let bound := ordinaryWidth n width
  have factorSmall : factor.factor ≤ n := by
    dsimp only [factor]
    rw [MeasuredFallbackFactorSearch.run_factor_exact]
    exact (RationalInstanceEdgeFactor.least_le_endpointCap A w).trans
      (RationalInstanceEdgeFactor.endpointCap_le_vertices A w)
  have positive : 1 ≤ bound := (show 1 ≤ controlWidth n by unfold controlWidth; omega).trans (le_max_right ..)
  have dim : n ≤ bound := (le_max_right width n).trans (le_max_left ..)
  have fields (e : Edge n) : StoredBounded w[e.1.val][e.2.val] bound :=
    BinaryFractionalWalkBounds.stored_mono (fit e) ((le_max_left width n).trans (le_max_left ..))
  have leastWork := Nat.add_le_add (MeasuredFallbackFactorSearch.run_setup_paid A w positive fields)
    (MeasuredFallbackFactorSearch.run_trialWork_paid A w positive (dim.trans bound.lt_two_pow_self.le) fields)
  have prepared := MeasuredFallbackBinaryHistory.original_width_paid A w factor.factor factorSmall
    (inputWidth := max width n) (fun e => BinaryFractionalWalkBounds.stored_mono (fit e) (le_max_left ..))
  simpa only [ordinary,Result.recorded,Nat.zero_add,ordinaryBudget,MeasuredFallbackConstruction.factorBudget,
    factor,bound,ordinaryWidth] using Nat.add_le_add leastWork prepared

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  MeasuredFallbackFamilyDispatch.select A w (fun C => ⟨C,0,0,0,0⟩)
    (fun _ => MeasuredFallbackConstruction.processed A w) (fun _ => ordinary A w)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).cuts = RationalOriginalEdgeSampler.cuts A w :=
  MeasuredFallbackFamilyDispatch.select_value A w _ _ _ Result.cuts (fun _ => rfl)
    (MeasuredFallbackConstruction.processed_value A w) (ordinary_value A w)

def budget {n : Nat} (A : Adjacency n) (w : Weights n) (width : Nat) : Nat :=
  max (ordinaryBudget A w width) (MeasuredFallbackConstruction.processedBudget A w width)

theorem cuts_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (cuts A w).recorded ≤ budget A w width := by
  have original := (ordinary_paid A w fit).trans (le_max_left _ (MeasuredFallbackConstruction.processedBudget A w width))
  have adjusted := (MeasuredFallbackConstruction.processed_paid A w fit).trans
    (le_max_right (ordinaryBudget A w width) _)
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

end DirectedFlowCutGap.MeasuredFallbackBinaryConstruction
