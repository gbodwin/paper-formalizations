import DirectedFlowCutGap.MeasuredFallbackResidualScan
import DirectedFlowCutGap.RationalResidualGuardedEdgeFamily

/-! Decide the legacy singleton and residual-budget branches from their
stored binary masses and exact paid mask. -/
namespace DirectedFlowCutGap.MeasuredFallbackResidualGuard

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower)
open MeasuredCommonArcs (maskSupport)
open MeasuredFallbackMassBackend (Backend checked)

structure Result (n : Nat) where
  singleton : Option (Finset (Edge n))
  useResidual : Bool
  work : Nat
  original : MeasuredFallbackResidualMass.Result

private def runWith {n : Nat} (original : MeasuredFallbackResidualMass.Result)
    (lookup : Nat → MeasuredFallbackResidualScan.Result n) : Result n :=
  if original.subunit then ⟨some ∅,false,original.work+1,original⟩
  else
    let residual := lookup original.lower
    let unit := BinaryRational.le BinaryRational.one residual.mass
    let prior := original.work+residual.work+unit.2
    if unit.1 then
      let within := BinaryRational.le residual.mass original.mass
      ⟨none,decide (0<n) && within.1,prior+within.2+4,original⟩
    else ⟨some (maskSupport residual.flags),false,prior+3,original⟩

def run {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  runWith (MeasuredFallbackResidualMass.build A w) (MeasuredFallbackResidualScan.build A w)

def runUsing {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) : Result n :=
  runWith (MeasuredFallbackResidualMass.buildUsing backend A w) (MeasuredFallbackResidualScan.buildUsing backend A w)

def runChecked {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  runUsing checked A w

private theorem original_value {n : Nat} (initial : MeasuredFallbackResidualMass.Result)
    (lookup : Nat → MeasuredFallbackResidualScan.Result n) : (runWith initial lookup).original = initial := by
  dsimp only [runWith]
  split
  · rfl
  · split <;> rfl

theorem runUsing_original {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) :
    (runUsing backend A w).original = MeasuredFallbackResidualMass.buildUsing backend A w :=
  original_value _ _

theorem runChecked_original {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runChecked A w).original = MeasuredFallbackResidualMass.buildChecked A w :=
  original_value _ _

theorem run_original {n : Nat} (A : Adjacency n) (w : Weights n) :
    (run A w).original = MeasuredFallbackResidualMass.build A w :=
  original_value _ _

private theorem le_value (a b : Fraction) :
    (BinaryRational.le a b).1 = true ↔ (decode a).value ≤ (decode b).value := by
  simp only [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true]

private theorem lower_fits {n : Nat} (A : Adjacency n) (w : Weights n) : certifiedLower A w ≤ n :=
  (RationalGuardedLargeBudgetEdgeFamily.certifiedLower_le A w).trans
    ((ExactFlowCutGap.efg_le_path_length n (totalEdgeWeight (graph A) (weights w))).trans (Nat.sub_le ..))

theorem run_shape {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let result := run A w
    result.singleton = RationalResidualGuardedEdgeFamily.singleton A w ∧
      (result.singleton = none → result.useResidual = RationalResidualGuardedEdgeFamily.useResidualBudget A w) := by
  let original := MeasuredFallbackResidualMass.build A w
  let residual := MeasuredFallbackResidualScan.build A w (certifiedLower A w)
  let total := RationalResidualBudgetEdgeFamily.residualTotal A w (certifiedLower A w)
  obtain ⟨mask,mass,_,_⟩ := MeasuredFallbackResidualScan.build_spec A w (lower_fits A w) fit
  have unit : (BinaryRational.le BinaryRational.one residual.mass).1=true ↔ 1 ≤ total := by
    rw [le_value]
    simp only [residual,total,mass,BinaryRational.decode_one,RawNonnegativeRational.Code.value_one]
  have limit : (BinaryRational.le residual.mass original.mass).1=true ↔ total ≤ originalTotal A w := by
    rw [le_value]
    simp only [residual,original,total,mass,MeasuredFallbackResidualMass.mass_value]
  have chosen : (decide (0<n) && (BinaryRational.le residual.mass original.mass).1) =
      RationalResidualGuardedEdgeFamily.useResidualBudget A w := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,limit,RationalResidualGuardedEdgeFamily.useResidualBudget,total]
  simp only [run,runWith,MeasuredFallbackResidualMass.subunit_value,MeasuredFallbackResidualMass.lower_value,
    RationalResidualGuardedEdgeFamily.singleton,decide_eq_true_eq]
  by_cases subunit : originalTotal A w < 1
  · simp only [ite_eq_left subunit]
    exact ⟨True.intro,fun impossible => by cases impossible⟩
  · simp only [ite_eq_right subunit]
    by_cases residualSmall : total < 1
    · have fails : ¬ (BinaryRational.le BinaryRational.one residual.mass).1 = true :=
        fun accepted => (not_le_of_gt residualSmall) (unit.mp accepted)
      have old : RationalResidualBudgetEdgeFamily.residualTotal A w (certifiedLower A w) < 1 := residualSmall
      simp only [residual] at fails
      simp only [ite_eq_right fails,ite_eq_left old,mask]
      exact ⟨True.intro,fun impossible => by cases impossible⟩
    · have passes := unit.mpr (le_of_not_gt residualSmall)
      have old : ¬ RationalResidualBudgetEdgeFamily.residualTotal A w (certifiedLower A w) < 1 := residualSmall
      simp only [residual] at passes
      simp only [ite_eq_left passes,ite_eq_right old]
      exact ⟨True.intro,fun _ => chosen⟩

private def widthFor (n width : Nat) : Nat :=
  n*n*(MeasuredFallbackResidualScan.adjustedWidth n width+1)+1

def budget (n width : Nat) : Nat :=
  MeasuredFallbackResidualMass.budget n width+MeasuredFallbackResidualScan.budget n width+
    2*(2048*(widthFor n width+1)^2)+4

theorem run_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w).work ≤ budget n width := by
  let original := MeasuredFallbackResidualMass.build A w
  let residual := MeasuredFallbackResidualScan.build A w original.lower
  let unit := BinaryRational.le BinaryRational.one residual.mass
  let within := BinaryRational.le residual.mass original.mass
  have originalFee := MeasuredFallbackResidualMass.build_paid A w one size fit
  have widthOrder : n*n*(width+1)+1 ≤ widthFor n width := by
    unfold widthFor MeasuredFallbackResidualScan.adjustedWidth MeasuredFallbackProcessedWeights.widthFor
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right ((le_max_right (2*n+2) width).trans (Nat.le_add_right ..)) 1)) 1
  have originalWidth : StoredBounded original.mass (widthFor n width) :=
    BinaryFractionalWalkBounds.stored_mono (MeasuredUnitBudgetPreparation.arcMass_bounds A w one fit).1 widthOrder
  have limit : original.lower ≤ n := by simpa only [original,MeasuredFallbackResidualMass.lower_value] using lower_fits A w
  obtain ⟨_,_,residualWidth,residualFee⟩ := MeasuredFallbackResidualScan.build_spec A w limit fit
  have unitWidth : StoredBounded BinaryRational.one (widthFor n width) := by
    constructor <;> simp only [BinaryRational.one,List.length_cons,List.length_nil,Nat.zero_add,widthFor] <;> omega
  have unitFee : unit.2 ≤ 2048*(widthFor n width+1)^2 := BinaryRational.le_charge unitWidth residualWidth
  have compared : within.2 ≤ 2048*(widthFor n width+1)^2 := BinaryRational.le_charge residualWidth originalWidth
  change original.work ≤ MeasuredFallbackResidualMass.budget n width at originalFee
  change residual.work ≤ MeasuredFallbackResidualScan.budget n width at residualFee
  dsimp only [run,runWith,budget]
  split
  · change original.work+1 ≤ _
    omega
  · split
    · change original.work+residual.work+unit.2+within.2+4 ≤ _
      omega
    · change original.work+residual.work+unit.2+3 ≤ _
      omega

theorem runUsing_shape {n : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) :
    let checked := runUsing backend A w
    let old := run A w
    (checked.singleton,checked.useResidual) = (old.singleton,old.useResidual) := by
  let current := MeasuredFallbackResidualMass.buildUsing backend A w
  let prior := MeasuredFallbackResidualMass.build A w
  have original := MeasuredFallbackResidualMass.buildUsing_shape backend A w
  have subunit : current.subunit = prior.subunit :=
    congrArg (fun (out : Fraction × Bool × Nat) => out.2.1) original
  have lower : current.lower = prior.lower := congrArg (fun (out : Fraction × Bool × Nat) => out.2.2) original
  have mass : current.mass = prior.mass := congrArg (fun (out : Fraction × Bool × Nat) => out.1) original
  have residual := MeasuredFallbackResidualScan.buildUsing_shape backend A w prior.lower
  have flags : (MeasuredFallbackResidualScan.buildUsing backend A w prior.lower).flags =
      (MeasuredFallbackResidualScan.build A w prior.lower).flags :=
    congrArg (fun (out : Adjacency n × Fraction) => out.1) residual
  have remaining : (MeasuredFallbackResidualScan.buildUsing backend A w prior.lower).mass =
      (MeasuredFallbackResidualScan.build A w prior.lower).mass :=
    congrArg (fun (out : Adjacency n × Fraction) => out.2) residual
  change ((runWith current _).singleton,(runWith current _).useResidual) =
    ((runWith prior _).singleton,(runWith prior _).useResidual)
  simp only [runWith,subunit,lower,mass,flags,remaining]
  by_cases early : prior.subunit = true
  · simp only [ite_eq_left early]
  · by_cases unit : (BinaryRational.le BinaryRational.one (MeasuredFallbackResidualScan.build A w prior.lower).mass).1=true
    · simp only [ite_eq_right early,ite_eq_left unit]
    · simp only [ite_eq_right early,ite_eq_right unit]

theorem runUsing_work {n width : Nat} (backend : Backend) (A : Adjacency n) (w : Weights n) (size : n.size ≤ width) :
    (runUsing backend A w).work ≤ (run A w).work+2*backend.budget n width := by
  let current := MeasuredFallbackResidualMass.buildUsing backend A w
  let prior := MeasuredFallbackResidualMass.build A w
  have original := MeasuredFallbackResidualMass.buildUsing_shape backend A w
  have subunit : current.subunit = prior.subunit :=
    congrArg (fun (out : Fraction × Bool × Nat) => out.2.1) original
  have lower : current.lower = prior.lower := congrArg (fun (out : Fraction × Bool × Nat) => out.2.2) original
  have mass : current.mass = prior.mass := congrArg (fun (out : Fraction × Bool × Nat) => out.1) original
  have originalAddress := backend.paid A w size
  have residualAddress := MeasuredFallbackResidualScan.buildUsing_work backend A w prior.lower size
  have originalFee : current.work = prior.work+(backend.build A w).addressWork :=
    MeasuredFallbackResidualMass.buildUsing_work backend A w
  have remaining : (MeasuredFallbackResidualScan.buildUsing backend A w prior.lower).mass =
      (MeasuredFallbackResidualScan.build A w prior.lower).mass :=
    congrArg (fun (out : Adjacency n × Fraction) => out.2) (MeasuredFallbackResidualScan.buildUsing_shape backend A w prior.lower)
  change (runWith current _).work ≤ (runWith prior _).work+_
  simp only [runWith,subunit,lower,mass,remaining,originalFee]
  by_cases early : prior.subunit = true
  · simp only [ite_eq_left early]
    omega
  · by_cases unit : (BinaryRational.le BinaryRational.one (MeasuredFallbackResidualScan.build A w prior.lower).mass).1=true
    · simp only [ite_eq_right early,ite_eq_left unit]
      omega
    · simp only [ite_eq_right early,ite_eq_right unit]
      omega

theorem runChecked_shape {n : Nat} (A : Adjacency n) (w : Weights n) :
    let measured := runChecked A w
    let old := run A w
    (measured.singleton,measured.useResidual) = (old.singleton,old.useResidual) :=
  runUsing_shape checked A w

theorem runChecked_work {n width : Nat} (A : Adjacency n) (w : Weights n) (size : n.size ≤ width) :
    (runChecked A w).work ≤ (run A w).work+2*MeasuredFallbackCheckedMass.budget n width :=
  runUsing_work checked A w size

end DirectedFlowCutGap.MeasuredFallbackResidualGuard
