import DirectedFlowCutGap.MeasuredFallbackCutEnumeration
import DirectedFlowCutGap.MeasuredFallbackTrialRows
import DirectedFlowCutGap.MeasuredFallbackSupport

/-! Assemble the exact factor query from measured closure checks and stored
trial rows, with the same integer bisection decisions and trial count. -/
namespace DirectedFlowCutGap.MeasuredFallbackFactorSearch

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge)
open BinaryRational (StoredBounded)
open RationalInstanceEdgeFactor (bisectCounted bisectCounted_value supportedRows supportCoordinates supportDimension
  endpointCap emptyCutAccepted leastSupportedWithBinaryWork leastSupportedWithCalls binaryProbe)

private theorem emptyCheck_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (StoredCorridorClosure.check A (demands A w) ∅).1 = emptyCutAccepted A w := by
  apply Bool.eq_iff_iff.mpr
  rw [StoredCorridorClosure.check_value,
    RationalExactEdgeOracle.corridorFeasible_iff,RationalInstanceEdgeFactor.emptyCutAccepted_iff]
  have demandSet : {e | e ∈ demands A w} = edgeThresholdDemands (graph A) (RationalEdgeThresholds.weights w) := by
    ext e
    exact RationalEdgeThresholds.demands_iff A w e
  rw [demandSet]

private def trial {n : Nat} (A : Adjacency n) (w : Weights n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (k : Nat) : Bool × Nat :=
  let prepared := MeasuredFallbackTrialRows.buildMasks A w (supportCoordinates A w) cuts k
  let solved := MeasuredBinaryElimination.solve (supportDimension A w) prepared.1
  (solved.1.isNone,prepared.2+solved.2)

private theorem trial_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (k : Nat) :
    (trial A w cuts k).1 = (binaryProbe A w (cuts.map StoredCorridorCutMask.toCut) k).1 := by
  simp only [trial,binaryProbe,MeasuredBinaryElimination.solve_value,MeasuredBinaryElimination.solveRational_value,
    MeasuredFallbackTrialRows.buildMasks_value,MeasuredFallbackTrialRows.build_value]
  rfl

structure Result where
  factor : Nat
  calls : Nat
  setup : Nat
  trialWork : Nat

def runWithSupport {n : Nat} (A : Adjacency n) (w : Weights n) (support : MeasuredFallbackSupport.Data n) : Result :=
  let hi := support.cap
  if hi=0 then ⟨0,0,support.scalarWork,0⟩
  else
    let ds := ChargedEdgeThresholdDemands.demands A w
    let empty := StoredCorridorClosure.check A ds.1 ∅
    let upfront := support.scalarWork+ds.2+empty.2
    if empty.1 then ⟨0,0,upfront,0⟩
    else if hi≤2 then ⟨1,0,upfront,0⟩
    else
      let cuts := MeasuredFallbackCutEnumeration.buildPreparedMasks A ds.1 support.zero
      let result := bisectCounted (trial A w cuts.1) (hi.log2+1) 1 hi
      ⟨result.1,result.2.1,upfront+cuts.2,result.2.2⟩

def run {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  runWithSupport A w (MeasuredFallbackSupport.build A w)

theorem run_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    ((run A w).factor,(run A w).calls) = leastSupportedWithCalls A w := by
  rw [← RationalInstanceEdgeFactor.leastSupportedWithBinaryWork_value]
  unfold run runWithSupport leastSupportedWithBinaryWork
  simp only [MeasuredFallbackSupport.build_cap,ChargedEdgeThresholdDemands.demands_value,emptyCheck_value]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp only [bisectCounted_value,trial_value,
          MeasuredFallbackCutEnumeration.buildPreparedMasks_value A w _ (MeasuredFallbackSupport.build_zero A w)]

theorem run_factor_exact {n : Nat} (A : Adjacency n) (w : Weights n) :
    (run A w).factor = RationalInstanceEdgeFactor.least A w :=
  (congrArg Prod.fst (run_value A w)).trans (RationalInstanceEdgeFactor.leastSupportedWithCalls_spec A w).1

def setupBudget (n width demandCount : Nat) : Nat :=
  n*n*(4*(width+1))+ChargedEdgeThresholdDemands.demandBudget n width+StoredCorridorClosure.checkBudget n demandCount+
    MeasuredFallbackCutEnumeration.preparedBudget n demandCount

theorem run_setup_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w).setup ≤ setupBudget n width (demands A w).length := by
  let support := MeasuredFallbackSupport.build A w
  let ds := ChargedEdgeThresholdDemands.demands A w
  have scan := MeasuredFallbackSupport.build_paid A w positive fit
  have listed := ChargedEdgeThresholdDemands.demands_paid A w (fun s t => fit (s,t))
  have closed := StoredCorridorClosure.check_paid A ds.1 ∅
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)] at closed
  have upfront := Nat.add_le_add (Nat.add_le_add scan listed) closed
  have inventory := MeasuredFallbackCutEnumeration.buildPrepared_paid A ds.1 support.zero
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)] at inventory
  dsimp only [run,runWithSupport]
  split
  · exact scan.trans (by unfold setupBudget; omega)
  · split
    · exact upfront.trans (Nat.le_add_right ..)
    · split
      · exact upfront.trans (Nat.le_add_right ..)
      · exact Nat.add_le_add upfront inventory

def perTrialBudget (dimension cuts width : Nat) : Nat :=
  MeasuredFallbackTrialRows.budgetUsing dimension cuts width 7+
    MeasuredBinaryElimination.workBudget dimension (dimension+cuts) (MeasuredFallbackTrialRows.outputWidth width)

private theorem trial_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (cuts : List (StoredCorridorCutMask.Mask n))
    (k : Nat) (positive : 1 ≤ width) (input : k ≤ 2^width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (trial A w cuts k).2 ≤ perTrialBudget (supportDimension A w) cuts.length width := by
  let prepared := MeasuredFallbackTrialRows.buildMasks A w (supportCoordinates A w) cuts k
  obtain ⟨fields,fee⟩ := MeasuredFallbackTrialRows.buildMasks_paid A w (supportCoordinates A w) cuts k positive input
    (fun i => fit (supportCoordinates A w i))
  have solver := MeasuredBinaryElimination.solve_paid (supportDimension A w)
    (show 1 ≤ MeasuredFallbackTrialRows.outputWidth width by unfold MeasuredFallbackTrialRows.outputWidth; omega)
    prepared.1 fields
  have count : prepared.1.length = supportDimension A w+cuts.length :=
    MeasuredFallbackTrialRows.buildMasks_length A w _ cuts k
  rw [count] at solver
  exact Nat.add_le_add fee solver

theorem run_trialWork_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (dimension : n ≤ 2^width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let cuts := RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w
    (run A w).trialWork ≤ ((endpointCap A w).log2+1)*perTrialBudget (supportDimension A w) cuts.length width := by
  have maxFactor : endpointCap A w ≤ 2^width := (RationalInstanceEdgeFactor.endpointCap_le_vertices A w).trans dimension
  simp only [run,runWithSupport,MeasuredFallbackSupport.build_cap]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · rw [ChargedEdgeThresholdDemands.demands_value]
        have count := congrArg List.length (MeasuredFallbackCutEnumeration.buildPreparedMasks_value A w _
          (MeasuredFallbackSupport.build_zero A w))
        simp only [List.length_map] at count
        rw [← count]
        exact RationalInstanceEdgeFactor.bisectCounted_paidWithin (trial A w _) _ _ _ _ _ maxFactor
          (fun k hk => trial_paid A w _ k positive hk fit)

end DirectedFlowCutGap.MeasuredFallbackFactorSearch
