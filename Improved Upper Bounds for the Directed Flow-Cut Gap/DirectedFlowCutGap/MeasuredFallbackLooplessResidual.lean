import DirectedFlowCutGap.MeasuredFallbackOffDiagonal
import DirectedFlowCutGap.MeasuredFallbackResidualScan
import DirectedFlowCutGap.MeasuredFallbackSequentialMass
import DirectedFlowCutGap.RationalLooplessResidualSingleton

/-! Check the off-diagonal residual and its subunit test with stored
binary masses. The lower factor and comparison budget use the original
graph mass, including its loops. -/
namespace DirectedFlowCutGap.MeasuredFallbackLooplessResidual

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le)
open MeasuredFallbackSequentialMass (backend)
open MeasuredFallbackOffDiagonal (offDiagonal)
open MeasuredCommonArcs (maskSupport)

structure Result (n : Nat) where
  lower : Nat
  flags : Adjacency n
  mass : Fraction
  fits : Bool
  small : Bool
  work : Nat

def run {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let original := MeasuredFallbackResidualMass.buildUsing backend A w
  let loopless := MeasuredFallbackOffDiagonal.build A
  let residual := MeasuredFallbackResidualScan.buildUsing backend loopless.1 w original.lower
  let within := BinaryRational.le residual.mass original.mass
  let atLeastOne := BinaryRational.le BinaryRational.one residual.mass
  ⟨original.lower,residual.flags,residual.mass,within.1,!atLeastOne.1,
    original.work+loopless.2+residual.work+within.2+atLeastOne.2+4⟩

private theorem comparison_value (a b : Fraction) :
    (BinaryRational.le a b).1 = true ↔ (decode a).value ≤ (decode b).value := by
  simp only [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true]

private theorem lower_fits {n : Nat} (A : Adjacency n) (w : Weights n) :
    certifiedLower A w ≤ n :=
  (certifiedLower_le A w).trans
    ((ExactFlowCutGap.efg_le_path_length n (totalEdgeWeight (graph A) (weights w))).trans (Nat.sub_le ..))

theorem run_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let result := run A w
    let residual := RationalLooplessResidualBudget.residualTotal A w (certifiedLower A w)
    result.lower = certifiedLower A w ∧
      maskSupport result.flags = RationalLooplessResidualSingleton.cut A w (certifiedLower A w) ∧
      (decode result.mass).value = residual ∧
      result.fits = decide (residual ≤ originalTotal A w) ∧ result.small = decide (residual < 1) := by
  let original := MeasuredFallbackResidualMass.buildUsing backend A w
  let L := offDiagonal A
  let residual := MeasuredFallbackResidualScan.buildUsing backend L w original.lower
  let expected := RationalLooplessResidualBudget.residualTotal A w (certifiedLower A w)
  have originalShape := MeasuredFallbackResidualMass.buildUsing_shape backend A w
  have lower : original.lower = certifiedLower A w :=
    (congrArg (fun data : Fraction × Bool × Nat => data.2.2) originalShape).trans
      (MeasuredFallbackResidualMass.lower_value A w)
  have originalMass : (decode original.mass).value = originalTotal A w :=
    (congrArg (fun data : Fraction × Bool × Nat => (decode data.1).value) originalShape).trans
      (MeasuredFallbackResidualMass.mass_value A w)
  have residualShape := MeasuredFallbackResidualScan.buildUsing_shape backend L w original.lower
  have ⟨mask,summed,_,_⟩ := MeasuredFallbackResidualScan.build_spec L w
    (show original.lower ≤ n from lower.trans_le (lower_fits A w)) fit
  have closedMass : (decode residual.mass).value = expected := by
    rw [show residual.mass = (MeasuredFallbackResidualScan.build L w original.lower).mass from
      congrArg Prod.snd residualShape,summed,lower,MeasuredFallbackOffDiagonal.residual_value]
  have closedMask : maskSupport residual.flags =
      RationalLooplessResidualSingleton.cut A w (certifiedLower A w) := by
    have flags : residual.flags = (MeasuredFallbackResidualScan.build L w original.lower).flags :=
      congrArg (fun data : Adjacency n × Fraction => data.1) residualShape
    rw [flags,mask,lower,MeasuredFallbackOffDiagonal.heavy_value,
      RationalLooplessResidualSingleton.cut]
  have within : (BinaryRational.le residual.mass original.mass).1 = decide (expected ≤ originalTotal A w) := by
    apply Bool.eq_iff_iff.mpr
    rw [comparison_value,closedMass,originalMass,decide_eq_true_eq]
  have atLeastOne : (BinaryRational.le BinaryRational.one residual.mass).1 = true ↔ 1 ≤ expected := by
    rw [comparison_value,closedMass,BinaryRational.decode_one,RawNonnegativeRational.Code.value_one]
  have small : (!(BinaryRational.le BinaryRational.one residual.mass).1) = decide (expected < 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,← not_le,← atLeastOne]
    cases (BinaryRational.le BinaryRational.one residual.mass).1 <;> decide
  simpa only [run,MeasuredFallbackOffDiagonal.build_value] using
    And.intro lower (And.intro closedMask (And.intro closedMass (And.intro within small)))

private def massWidth (n width : Nat) : Nat :=
  n*n*(MeasuredFallbackResidualScan.adjustedWidth n width+1)+1

def budget (n width : Nat) : Nat :=
  MeasuredFallbackResidualMass.budget n width+MeasuredFallbackOffDiagonal.budget n width+
    MeasuredFallbackResidualScan.budget n width+2*backend.budget n width+
    2*(2048*(massWidth n width+1)^2)+4

theorem run_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w).work ≤ budget n width := by
  let original := MeasuredFallbackResidualMass.buildUsing backend A w
  let L := offDiagonal A
  let residual := MeasuredFallbackResidualScan.buildUsing backend L w original.lower
  have originalShape := MeasuredFallbackResidualMass.buildUsing_shape backend A w
  have lower : original.lower = certifiedLower A w :=
    (congrArg (fun data : Fraction × Bool × Nat => data.2.2) originalShape).trans
      (MeasuredFallbackResidualMass.lower_value A w)
  have originalField : original.mass = (MeasuredUnitBudgetPreparation.arcMass A w).1 :=
    congrArg (fun data : Fraction × Bool × Nat => data.1) originalShape
  have originalWork := MeasuredFallbackResidualMass.build_paid A w one size fit
  have originalAddress := backend.paid A w size
  have originalDelta := MeasuredFallbackResidualMass.buildUsing_work backend A w
  have graphFee := MeasuredFallbackOffDiagonal.build_paid A size
  have limit : original.lower ≤ n := lower.trans_le (lower_fits A w)
  obtain ⟨_,_,residualWidth,residualWork⟩ := MeasuredFallbackResidualScan.build_spec L w limit fit
  have residualDelta := MeasuredFallbackResidualScan.buildUsing_work backend L w original.lower size
  have residualField : residual.mass = (MeasuredFallbackResidualScan.build L w original.lower).mass :=
    congrArg Prod.snd (MeasuredFallbackResidualScan.buildUsing_shape backend L w original.lower)
  rw [← residualField] at residualWidth
  change StoredBounded residual.mass (massWidth n width) at residualWidth
  have widthOrder : n*n*(width+1)+1 ≤ massWidth n width := by
    unfold massWidth MeasuredFallbackResidualScan.adjustedWidth MeasuredFallbackProcessedWeights.widthFor
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right ((le_max_right (2*n+2) width).trans (Nat.le_add_right ..)) 1)) 1
  have originalWidth : StoredBounded original.mass (massWidth n width) := by
    rw [originalField]
    exact BinaryFractionalWalkBounds.stored_mono (MeasuredUnitBudgetPreparation.arcMass_bounds A w one fit).1 widthOrder
  have unitWidth : StoredBounded BinaryRational.one (massWidth n width) := by
    constructor <;> simp only [BinaryRational.one,List.length_cons,List.length_nil,Nat.zero_add,massWidth] <;> omega
  have compared := BinaryRational.le_charge residualWidth originalWidth
  have subunit := BinaryRational.le_charge unitWidth residualWidth
  change (MeasuredFallbackResidualMass.build A w).work ≤ MeasuredFallbackResidualMass.budget n width at originalWork
  change (MeasuredFallbackResidualScan.build L w original.lower).work ≤ MeasuredFallbackResidualScan.budget n width at residualWork
  change residual.work ≤ _ at residualDelta
  change original.work = _ at originalDelta
  simp only [run,MeasuredFallbackOffDiagonal.build_value,budget]
  change original.work+(MeasuredFallbackOffDiagonal.build A).2+residual.work+
    (BinaryRational.le residual.mass original.mass).2+(BinaryRational.le BinaryRational.one residual.mass).2+4 ≤ _
  omega

private def fromDecoded (decoded : Option (Σ n, Adjacency n × Weights n)) (tape : Bits) :
    Option (Σ n, Finset (Edge n) × Bits) × Nat :=
  match decoded with
  | none => (none,0)
  | some ⟨n,A,w⟩ =>
    let checked := run A w
    let result := if checked.small then some ⟨n,maskSupport checked.flags,tape⟩ else none
    (result,checked.work)

def drawSource (source tape : Bits) : Option (Σ n, Finset (Edge n) × Bits) × Nat :=
  fromDecoded (MeasuredRescaleWire.unpack source) tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = RationalLooplessResidualSingleton.drawSource source tape := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none => simp [drawSource,fromDecoded,RationalLooplessResidualSingleton.drawSource,decoded]
  | some input =>
    rcases input with ⟨n,A,w⟩
    have fields := (MeasuredRescaleWire.unpack_fields decoded).2
    obtain ⟨_,mask,_,_,small⟩ := run_spec A w (fun e => fields e.1 e.2)
    by_cases accepted : RationalLooplessResidualBudget.residualTotal A w (certifiedLower A w) < 1 <;>
      simp [drawSource,fromDecoded,RationalLooplessResidualSingleton.drawSource,decoded,small,mask,
        RationalLooplessResidualSingleton.choose,accepted]

theorem drawSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    drawSource source tape = (none,0) := by
  simp only [drawSource,fromDecoded,invalid]

theorem drawSource_paid {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (drawSource source tape).2 ≤ budget n (source.length+1) := by
  obtain ⟨dim,fields⟩ := MeasuredRescaleWire.unpack_fields decoded
  have size := (Nat.size_le.mpr n.lt_two_pow_self).trans (dim.trans (Nat.le_succ _))
  have fit (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
  simp only [drawSource,fromDecoded,decoded]
  exact run_paid A w (Nat.le_add_left 1 source.length) size fit

def drawWithParsingFee (source tape : Bits) : Option (Σ n, Finset (Edge n) × Bits) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  let result := fromDecoded parsed.1 tape
  (result.1,parsed.2+result.2)

theorem drawWithParsingFee_refines (source tape : Bits) :
    let result := drawSource source tape
    drawWithParsingFee source tape = (result.1,(MeasuredRescaleWire.unpackPaid source).2+result.2) := by
  simp only [drawWithParsingFee,drawSource,MeasuredRescaleWire.unpackPaid_value]

theorem drawWithParsingFee_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    drawWithParsingFee source tape = (none,(MeasuredRescaleWire.unpackPaid source).2) := by
  rw [drawWithParsingFee_refines,drawSource_invalid invalid,Nat.add_zero]

theorem drawWithParsingFee_paid {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (drawWithParsingFee source tape).2 ≤ MeasuredRescaleWire.unpackBudget n source.length+
      budget n (source.length+1) := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  rw [MeasuredRescaleWire.unpackPaid_value,decoded,Option.map_some,Option.getD_some] at parser
  rw [drawWithParsingFee_refines]
  exact Nat.add_le_add parser (drawSource_paid decoded)

end DirectedFlowCutGap.MeasuredFallbackLooplessResidual
