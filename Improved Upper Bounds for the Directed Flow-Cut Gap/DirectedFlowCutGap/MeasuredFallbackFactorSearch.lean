import DirectedFlowCutGap.MeasuredFallbackCutEnumeration
import DirectedFlowCutGap.MeasuredFallbackTrialRows
import DirectedFlowCutGap.MeasuredFallbackSupport
import DirectedFlowCutGap.MeasuredFallbackCheckedSupport
import DirectedFlowCutGap.MeasuredFallbackCoordinates

/-! Assemble the exact factor query from measured closure checks and stored
trial rows, with the same integer bisection decisions and trial count. -/
namespace DirectedFlowCutGap.MeasuredFallbackFactorSearch

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight)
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

private def trialUsing {n : Nat} (A : Adjacency n) (w : Weights n)
    (coordinates : Fin (supportDimension A w) → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (k : Nat) : Bool × Nat :=
  let prepared := MeasuredFallbackTrialRows.buildMasks A w coordinates cuts k
  let solved := MeasuredBinaryElimination.solve (supportDimension A w) prepared.1
  (solved.1.isNone,prepared.2+solved.2)

private def trial {n : Nat} (A : Adjacency n) (w : Weights n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (k : Nat) : Bool × Nat :=
  trialUsing A w (supportCoordinates A w) cuts k

private theorem trial_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (k : Nat) :
    (trial A w cuts k).1 = (binaryProbe A w (cuts.map StoredCorridorCutMask.toCut) k).1 := by
  simp only [trial,trialUsing,binaryProbe,MeasuredBinaryElimination.solve_value,MeasuredBinaryElimination.solveRational_value,
    MeasuredFallbackTrialRows.buildMasks_value,MeasuredFallbackTrialRows.build_value]
  rfl

structure Result where
  factor : Nat
  calls : Nat
  setup : Nat
  trialWork : Nat

private def runPreparedWith {n : Nat} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi supportWork : Nat) (prepareTrial : List (StoredCorridorCutMask.Mask n) → (Nat → Bool × Nat) × Nat) : Result :=
  if hi=0 then ⟨0,0,supportWork,0⟩
  else
    let ds := ChargedEdgeThresholdDemands.demands A w
    let empty := StoredCorridorClosure.check A ds.1 ∅
    let upfront := supportWork+ds.2+empty.2
    if empty.1 then ⟨0,0,upfront,0⟩
    else if hi≤2 then ⟨1,0,upfront,0⟩
    else
      let cuts := MeasuredFallbackCutEnumeration.buildPreparedMasks A ds.1 zero
      let prepared := prepareTrial cuts.1
      let result := bisectCounted prepared.1 (hi.log2+1) 1 hi
      ⟨result.1,result.2.1,upfront+cuts.2+prepared.2,result.2.2⟩

private def runPrepared {n : Nat} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi supportWork : Nat) : Result :=
  runPreparedWith A w zero hi supportWork (fun cuts => (trial A w cuts,0))

def runWithSupport {n : Nat} (A : Adjacency n) (w : Weights n) (support : MeasuredFallbackSupport.Data n) : Result :=
  runPrepared A w support.zero support.cap support.scalarWork

def run {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  runWithSupport A w (MeasuredFallbackSupport.build A w)

theorem run_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    ((run A w).factor,(run A w).calls) = leastSupportedWithCalls A w := by
  rw [← RationalInstanceEdgeFactor.leastSupportedWithBinaryWork_value]
  unfold run runWithSupport runPrepared runPreparedWith leastSupportedWithBinaryWork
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

private def setupBudgetWith (n width demandCount supportWork : Nat) : Nat :=
  supportWork+ChargedEdgeThresholdDemands.demandBudget n width+StoredCorridorClosure.checkBudget n demandCount+
    MeasuredFallbackCutEnumeration.preparedBudget n demandCount

def setupBudget (n width demandCount : Nat) : Nat :=
  setupBudgetWith n width demandCount (n*n*(4*(width+1)))

private theorem runPrepared_paid {n width supportWork bound : Nat} (A : Adjacency n) (w : Weights n)
    (zero : Finset (Edge n)) (hi : Nat) (scan : supportWork ≤ bound)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runPrepared A w zero hi supportWork).setup ≤ setupBudgetWith n width (demands A w).length bound := by
  let ds := ChargedEdgeThresholdDemands.demands A w
  have listed := ChargedEdgeThresholdDemands.demands_paid A w (fun s t => fit (s,t))
  have closed := StoredCorridorClosure.check_paid A ds.1 ∅
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)] at closed
  have upfront := Nat.add_le_add (Nat.add_le_add scan listed) closed
  have inventory := MeasuredFallbackCutEnumeration.buildPrepared_paid A ds.1 zero
  rw [congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)] at inventory
  dsimp only [runPrepared,runPreparedWith,Nat.add_zero]
  split
  · exact scan.trans (by unfold setupBudgetWith; omega)
  · split
    · exact upfront.trans (Nat.le_add_right ..)
    · split
      · exact upfront.trans (Nat.le_add_right ..)
      · exact Nat.add_le_add upfront inventory

theorem run_setup_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w).setup ≤ setupBudget n width (demands A w).length :=
  runPrepared_paid A w _ _ (MeasuredFallbackSupport.build_paid A w positive fit) fit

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
  simp only [run,runWithSupport,runPrepared,runPreparedWith,MeasuredFallbackSupport.build_cap]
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

def runCheckedWith {n : Nat} (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) : Result :=
  let bits := MeasuredFallbackCheckedSupport.cap support
  let limit := DirectNaturalView.decode bits.1
  runPrepared A w support.zero limit.1 (support.work+bits.2+limit.2)

def runChecked {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  runCheckedWith A w (MeasuredFallbackCheckedSupport.build A w)

private theorem runPrepared_shape {n : Nat} (A : Adjacency n) (w : Weights n)
    (zero : Finset (Edge n)) (cap a b : Nat) :
    let first := runPrepared A w zero cap a
    let second := runPrepared A w zero cap b
    (first.factor,first.calls,first.trialWork) = (second.factor,second.calls,second.trialWork) := by
  dsimp only [runPrepared,runPreparedWith]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem runChecked_shape {n : Nat} (A : Adjacency n) (w : Weights n) :
    ((runChecked A w).factor,(runChecked A w).calls,(runChecked A w).trialWork) =
      ((run A w).factor,(run A w).calls,(run A w).trialWork) := by
  simp only [runChecked,runCheckedWith,run,runWithSupport,DirectNaturalView.decode_eq,
    BinaryNaturalView.decode_value,MeasuredFallbackCheckedSupport.cap_value,MeasuredFallbackSupport.build_cap,
    MeasuredFallbackCheckedSupport.build_zero]
  exact runPrepared_shape A w _ _ _ _

theorem runChecked_factor_exact {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runChecked A w).factor = RationalInstanceEdgeFactor.least A w :=
  (congrArg Prod.fst (runChecked_shape A w)).trans (run_factor_exact A w)

def checkedSupportBudget (n width : Nat) : Nat :=
  MeasuredFallbackCheckedSupport.budget n width+MeasuredFallbackEndpointMask.budget n+16*(n+1)^2

def checkedSetupBudget (n width demandCount : Nat) : Nat :=
  setupBudgetWith n width demandCount (checkedSupportBudget n width)

theorem checkedSetupBudget_le (n width demandCount : Nat) :
    checkedSetupBudget n width demandCount ≤ setupBudget n width demandCount+checkedSupportBudget n width := by
  unfold checkedSetupBudget setupBudget setupBudgetWith
  omega

theorem runChecked_setup_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (dim : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runChecked A w).setup ≤ checkedSetupBudget n width (demands A w).length := by
  let support := MeasuredFallbackCheckedSupport.build A w
  let counted := MeasuredFallbackCheckedSupport.cap support
  have countWidth : counted.1.length ≤ n := (MeasuredFallbackEndpointMask.run_spec _).2.1
  have decoded : (DirectNaturalView.decode counted.1).2 ≤ 16*(n+1)^2 := by
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid _).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right countWidth 1) 2))
  exact runPrepared_paid A w support.zero _ (Nat.add_le_add
    (Nat.add_le_add (MeasuredFallbackCheckedSupport.build_paid A w dim fit)
      (MeasuredFallbackCheckedSupport.cap_paid support)) decoded) fit

theorem runChecked_trialWork_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (dimension : n ≤ 2^width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let cuts := RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w
    (runChecked A w).trialWork ≤ ((endpointCap A w).log2+1)*perTrialBudget (supportDimension A w) cuts.length width := by
  have same : (runChecked A w).trialWork = (run A w).trialWork :=
    congrArg (fun (result : Nat × Nat × Nat) => result.2.2) (runChecked_shape A w)
  rw [same]
  exact run_trialWork_paid A w positive dimension fit

private def prepareCoordinates {n : Nat} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (StoredCorridorCutMask.Mask n)) : (Nat → Bool × Nat) × Nat :=
  let stored := MeasuredFallbackCoordinates.build A w flags exactFlags
  (trialUsing A w stored.1.get cuts,stored.2)

private theorem prepareCoordinates_value {n : Nat} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (StoredCorridorCutMask.Mask n)) :
    (prepareCoordinates A w flags exactFlags cuts).1 = trial A w cuts := by
  unfold prepareCoordinates trial
  dsimp only
  congr 1
  funext i
  exact MeasuredFallbackCoordinates.build_value A w flags exactFlags i

def runWithCoordinateFlags {n : Nat} (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  let bits := MeasuredFallbackCheckedSupport.cap support
  let limit := DirectNaturalView.decode bits.1
  runPreparedWith A w support.zero limit.1 (support.work+bits.2+limit.2)
    (prepareCoordinates A w flags exactFlags)

def runWithCoordinates {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithCoordinateFlags A w stored.1 stored.2 (MeasuredFallbackCheckedSupport.flags_value A w)

theorem runWithCoordinates_shape {n : Nat} (A : Adjacency n) (w : Weights n) :
    ((runWithCoordinates A w).factor,(runWithCoordinates A w).calls,(runWithCoordinates A w).trialWork) =
      ((runChecked A w).factor,(runChecked A w).calls,(runChecked A w).trialWork) := by
  let stored := MeasuredFallbackCheckedSupport.build A w
  let bits := MeasuredFallbackCheckedSupport.cap stored
  let limit := DirectNaturalView.decode bits.1
  let work := stored.work+bits.2+limit.2
  let flags := (MeasuredFallbackCheckedSupport.buildWithFlags A w).2
  let fresh := runPreparedWith A w stored.zero limit.1 work
    (prepareCoordinates A w flags (MeasuredFallbackCheckedSupport.flags_value A w))
  let prior := runPrepared A w stored.zero limit.1 work
  change (fresh.factor,fresh.calls,fresh.trialWork) = (prior.factor,prior.calls,prior.trialWork)
  dsimp only [fresh,prior,runPrepared,runPreparedWith]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rw [prepareCoordinates_value]

theorem runWithCoordinates_setup_delta {n width : Nat} (A : Adjacency n) (w : Weights n)
    (dim : n.size ≤ width) :
    (runWithCoordinates A w).setup ≤ (runChecked A w).setup+
      MeasuredFallbackCoordinates.budget n width := by
  let stored := MeasuredFallbackCheckedSupport.build A w
  let bits := MeasuredFallbackCheckedSupport.cap stored
  let limit := DirectNaturalView.decode bits.1
  let work := stored.work+bits.2+limit.2
  let flags := (MeasuredFallbackCheckedSupport.buildWithFlags A w).2
  let fresh := runPreparedWith A w stored.zero limit.1 work
    (prepareCoordinates A w flags (MeasuredFallbackCheckedSupport.flags_value A w))
  let prior := runPrepared A w stored.zero limit.1 work
  change fresh.setup ≤ _
  change fresh.setup ≤ prior.setup+_
  dsimp only [fresh,prior,runPrepared,runPreparedWith,Nat.add_zero]
  split
  · exact Nat.le_add_right ..
  · split
    · exact Nat.le_add_right ..
    · split
      · exact Nat.le_add_right ..
      · exact Nat.add_le_add_left (MeasuredFallbackCoordinates.build_paid A w flags
          (MeasuredFallbackCheckedSupport.flags_value A w) dim) _

theorem runWithCoordinates_setup_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (dim : n.size ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runWithCoordinates A w).setup ≤ checkedSetupBudget n width (demands A w).length+
      MeasuredFallbackCoordinates.budget n width :=
  (runWithCoordinates_setup_delta A w dim).trans (Nat.add_le_add_right (runChecked_setup_paid A w dim fit) _)

end DirectedFlowCutGap.MeasuredFallbackFactorSearch
