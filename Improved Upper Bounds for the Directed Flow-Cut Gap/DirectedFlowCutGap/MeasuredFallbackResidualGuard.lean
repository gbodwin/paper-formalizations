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

structure Result (n : Nat) where
  singleton : Option (Finset (Edge n))
  useResidual : Bool
  work : Nat
  original : MeasuredFallbackResidualMass.Result

def run {n : Nat} (A : Adjacency n) (w : Weights n) : Result n :=
  let original := MeasuredFallbackResidualMass.build A w
  if original.subunit then ⟨some ∅,false,original.work+1,original⟩
  else
    let residual := MeasuredFallbackResidualScan.build A w original.lower
    let unit := BinaryRational.le BinaryRational.one residual.mass
    let prior := original.work+residual.work+unit.2
    if unit.1 then
      let within := BinaryRational.le residual.mass original.mass
      ⟨none,decide (0<n) && within.1,prior+within.2+4,original⟩
    else ⟨some (maskSupport residual.flags),false,prior+3,original⟩

theorem run_original {n : Nat} (A : Adjacency n) (w : Weights n) :
    (run A w).original = MeasuredFallbackResidualMass.build A w := by
  dsimp only [run]
  split
  · rfl
  · split <;> rfl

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
  simp only [run,MeasuredFallbackResidualMass.subunit_value,MeasuredFallbackResidualMass.lower_value,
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
  dsimp only [run,budget]
  split
  · change original.work+1 ≤ _
    omega
  · split
    · change original.work+residual.work+unit.2+within.2+4 ≤ _
      omega
    · change original.work+residual.work+unit.2+3 ≤ _
      omega

end DirectedFlowCutGap.MeasuredFallbackResidualGuard
