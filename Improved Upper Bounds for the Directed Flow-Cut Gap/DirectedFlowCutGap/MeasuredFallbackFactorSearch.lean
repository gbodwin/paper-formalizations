import DirectedFlowCutGap.MeasuredFallbackCutEnumeration
import DirectedFlowCutGap.MeasuredFallbackTrialRows
import DirectedFlowCutGap.MeasuredFallbackSupport
import DirectedFlowCutGap.MeasuredFallbackCheckedSupport
import DirectedFlowCutGap.MeasuredFallbackCoordinates
import DirectedFlowCutGap.MeasuredFallbackCoordinateReads
import DirectedFlowCutGap.MeasuredFactorBisectionControl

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

def runPreparedWithTests {n : ℕ} {Oracle : Type} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (supportWork : ℕ) (isZero : Bool × ℕ) (isSmall : Unit → Bool × ℕ)
    (prepareTrial : List (StoredCorridorCutMask.Mask n) → Oracle × ℕ)
    (search : Oracle → MeasuredFactorBisectionControl.Run) : Result :=
  let prior := supportWork+isZero.2
  if isZero.1 then ⟨0,0,prior,0⟩
  else
    let ds := ChargedEdgeThresholdDemands.demands A w
    let empty := StoredCorridorClosure.check A ds.1 ∅
    let upfront := prior+ds.2+empty.2
    if empty.1 then ⟨0,0,upfront,0⟩
    else
      let small := isSmall ()
      let upfront := upfront+small.2
      if small.1 then ⟨1,0,upfront,0⟩
      else
        let cuts := MeasuredFallbackCutEnumeration.buildPreparedMasks A ds.1 zero
        let prepared := prepareTrial cuts.1
        let result := search prepared.1
        ⟨result.factor,result.trials,upfront+cuts.2+prepared.2+result.controlWork,result.trialWork⟩

def runPreparedWithSearch {n : Nat} {Oracle : Type} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi supportWork : Nat) (prepareTrial : List (StoredCorridorCutMask.Mask n) → Oracle × Nat)
    (search : Oracle → Nat → MeasuredFactorBisectionControl.Run) : Result :=
  runPreparedWithTests A w zero supportWork (decide (hi=0),0) (fun _ => (decide (hi≤2),0))
    prepareTrial (fun oracle => search oracle hi)

theorem runPreparedWithSearch_eq {n : Nat} {Oracle : Type} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi supportWork : Nat) (prepareTrial : List (StoredCorridorCutMask.Mask n) → Oracle × Nat)
    (search : Oracle → Nat → MeasuredFactorBisectionControl.Run) :
    runPreparedWithSearch A w zero hi supportWork prepareTrial search =
      (if hi=0 then ⟨0,0,supportWork,0⟩
  else
    let ds := ChargedEdgeThresholdDemands.demands A w
    let empty := StoredCorridorClosure.check A ds.1 ∅
    let upfront := supportWork+ds.2+empty.2
    if empty.1 then ⟨0,0,upfront,0⟩
    else if hi≤2 then ⟨1,0,upfront,0⟩
    else
      let cuts := MeasuredFallbackCutEnumeration.buildPreparedMasks A ds.1 zero
      let prepared := prepareTrial cuts.1
      let result := search prepared.1 hi
      ⟨result.factor,result.trials,upfront+cuts.2+prepared.2+result.controlWork,result.trialWork⟩) := by
  simp only [runPreparedWithSearch,runPreparedWithTests,Nat.add_zero,decide_eq_true_eq]

private def countedSearch (accept : Nat → Bool × Nat) (hi : Nat) : MeasuredFactorBisectionControl.Run :=
  let result := bisectCounted accept (hi.log2+1) 1 hi
  ⟨result.1,result.2.1,result.2.2,0⟩

private def runPreparedWith {n : Nat} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi supportWork : Nat) (prepareTrial : List (StoredCorridorCutMask.Mask n) → (Nat → Bool × Nat) × Nat) : Result :=
  runPreparedWithSearch A w zero hi supportWork prepareTrial countedSearch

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
  unfold run runWithSupport runPrepared runPreparedWith countedSearch leastSupportedWithBinaryWork
  simp only [runPreparedWithSearch_eq]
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
  simp only [runPrepared,runPreparedWith,runPreparedWithSearch_eq,countedSearch,Nat.add_zero]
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
  simp only [run,runWithSupport,runPrepared,runPreparedWith,runPreparedWithSearch_eq,countedSearch,MeasuredFallbackSupport.build_cap]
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
  simp only [runPrepared,runPreparedWith,runPreparedWithSearch_eq,countedSearch]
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
  simp only [fresh,prior,runPrepared,runPreparedWith,runPreparedWithSearch_eq,countedSearch]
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
  simp only [fresh,prior,runPrepared,runPreparedWith,runPreparedWithSearch_eq,countedSearch,Nat.add_zero]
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

def indexedTrial {n : Nat} (A : Adjacency n) (w : Weights n)
    (coordinates : Vector (Edge n) (supportDimension A w)) (cuts : List (StoredCorridorCutMask.Mask n)) (k : Nat) :
    Bool × Nat :=
  let stored := MeasuredFallbackCoordinateReads.build A w coordinates cuts k
  let solved := MeasuredBinaryElimination.solve (supportDimension A w) stored.rows
  (solved.1.isNone,stored.arithmeticWork+solved.2+stored.coordinateWork)

private theorem indexedTrial_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (coordinates : Vector (Edge n) (supportDimension A w)) (cuts : List (StoredCorridorCutMask.Mask n))
    (exactCoords : coordinates.get = supportCoordinates A w) (k : Nat) :
    indexedTrial A w coordinates cuts k =
      ((trial A w cuts k).1,(trial A w cuts k).2+
        (MeasuredFallbackCoordinateReads.build A w coordinates cuts k).coordinateWork) := by
  let stored := MeasuredFallbackCoordinateReads.build A w coordinates cuts k
  let reference := MeasuredFallbackTrialRows.buildMasks A w (supportCoordinates A w) cuts k
  have value : (stored.rows,stored.arithmeticWork) = reference := by
    simpa only [exactCoords] using MeasuredFallbackCoordinateReads.build_value A w coordinates cuts k
  have rows : stored.rows = reference.1 := congrArg Prod.fst value
  have fee : stored.arithmeticWork = reference.2 := congrArg Prod.snd value
  change ((MeasuredBinaryElimination.solve (supportDimension A w) stored.rows).1.isNone,
    stored.arithmeticWork+(MeasuredBinaryElimination.solve (supportDimension A w) stored.rows).2+stored.coordinateWork) = _
  rw [rows,fee]
  rfl

def prepareIndexedCoordinates {n : Nat} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (StoredCorridorCutMask.Mask n)) : (Nat → Bool × Nat) × Nat :=
  let stored := MeasuredFallbackCoordinates.build A w flags exactFlags
  (indexedTrial A w stored.1 cuts,stored.2)

private theorem prepareIndexedCoordinates_decision {n : Nat} (A : Adjacency n) (w : Weights n)
    (flags : Adjacency n) (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (StoredCorridorCutMask.Mask n)) :
    (fun k => ((prepareIndexedCoordinates A w flags exactFlags cuts).1 k).1) = fun k => (trial A w cuts k).1 := by
  funext k
  have same := indexedTrial_value A w _ cuts (funext (MeasuredFallbackCoordinates.build_value A w flags exactFlags)) k
  change (indexedTrial A w (MeasuredFallbackCoordinates.build A w flags exactFlags).1 cuts k).1 = _
  rw [same]

def runWithIndexedCoordinateFlags {n : Nat} (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  let bits := MeasuredFallbackCheckedSupport.cap support
  let limit := DirectNaturalView.decode bits.1
  runPreparedWith A w support.zero limit.1 (support.work+bits.2+limit.2)
    (prepareIndexedCoordinates A w flags exactFlags)

def runWithIndexedCoordinates {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithIndexedCoordinateFlags A w stored.1 stored.2 (MeasuredFallbackCheckedSupport.flags_value A w)

theorem runWithIndexedCoordinates_decisions {n : Nat} (A : Adjacency n) (w : Weights n) :
    ((runWithIndexedCoordinates A w).factor,(runWithIndexedCoordinates A w).calls) =
      ((runWithCoordinates A w).factor,(runWithCoordinates A w).calls) := by
  simp only [runWithIndexedCoordinates,runWithIndexedCoordinateFlags,runWithCoordinates,
    runWithCoordinateFlags,runPreparedWith,runPreparedWithSearch_eq,countedSearch]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rw [bisectCounted_value,bisectCounted_value,prepareIndexedCoordinates_decision,prepareCoordinates_value]

theorem runWithIndexedCoordinates_setup {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithIndexedCoordinates A w).setup = (runWithCoordinates A w).setup := by
  simp only [runWithIndexedCoordinates,runWithIndexedCoordinateFlags,runWithCoordinates,
    runWithCoordinateFlags,runPreparedWith,runPreparedWithSearch_eq,countedSearch]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem coordinateCount_le {n : Nat} (A : Adjacency n) (w : Weights n) : supportDimension A w ≤ n*n := by
  rw [RationalInstanceEdgeFactor.supportDimension_eq]
  simpa only [Edge,Fintype.card_prod,Fintype.card_fin] using
    (Finset.card_le_univ ((Finset.univ : Finset (Edge n)).filter fun e => 0 < originalWeight A w e))

private theorem counted_delta (current previous : Nat → Bool × Nat) (extra fuel lo hi : Nat)
    (same : ∀ k, (current k).1 = (previous k).1)
    (paid : ∀ k, (current k).2 ≤ (previous k).2+extra) :
    (bisectCounted current fuel lo hi).2.2 ≤ (bisectCounted previous fuel lo hi).2.2+fuel*extra := by
  induction fuel generalizing lo hi with
  | zero => simp [bisectCounted]
  | succ fuel ih =>
    by_cases interval : lo < hi
    · let mid := lo+(hi-lo)/2
      have reached := paid mid
      have high := ih lo mid
      have low := ih (mid+1) hi
      have decisions := same mid
      simp only [bisectCounted,interval,ite_true,Nat.succ_mul]
      change (current mid).2+
          (if (current mid).1 then bisectCounted current fuel lo mid
            else bisectCounted current fuel (mid+1) hi).2.2 ≤
        (previous mid).2+
          (if (previous mid).1 then bisectCounted previous fuel lo mid
            else bisectCounted previous fuel (mid+1) hi).2.2+
          (fuel*extra+extra)
      rw [decisions]
      by_cases take : (previous mid).1 = true
      · simp only [take,ite_true]
        omega
      · simp only [take,Bool.false_eq_true,ite_false]
        omega
    · simp only [bisectCounted,interval,ite_false,Nat.zero_le]

def indexedTrialAllowance {n : Nat} (A : Adjacency n) (w : Weights n) : Nat :=
  ((endpointCap A w).log2+1)*MeasuredFallbackCoordinateReads.budget (supportDimension A w) (n*n)

theorem indexedTrialAllowance_le {n length : Nat} (A : Adjacency n) (w : Weights n) (dim : n ≤ length) :
    indexedTrialAllowance A w ≤ (length.log2+1)*MeasuredFallbackCoordinateReads.budget (length*length) (length*length) := by
  have cells := Nat.mul_le_mul dim dim
  have trials : (endpointCap A w).log2+1 ≤ length.log2+1 := by
    simpa only [Nat.log2_eq_log_two] using Nat.add_le_add_right (Nat.log_mono_right (b := 2)
      ((RationalInstanceEdgeFactor.endpointCap_le_vertices A w).trans dim)) 1
  have reads : BinaryVectorAccess.budget (n*n) ≤ BinaryVectorAccess.budget (length*length) := by
    unfold BinaryVectorAccess.budget
    gcongr
  exact Nat.mul_le_mul trials (Nat.mul_le_mul ((coordinateCount_le A w).trans cells) reads)

theorem runWithIndexedCoordinates_trialWork_delta {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithIndexedCoordinates A w).trialWork ≤ (runWithCoordinates A w).trialWork+indexedTrialAllowance A w := by
  let flags := (MeasuredFallbackCheckedSupport.buildWithFlags A w).2
  have exactFlags := MeasuredFallbackCheckedSupport.flags_value A w
  let coordinates := (MeasuredFallbackCoordinates.build A w flags exactFlags).1
  have coordinateFits : (supportDimension A w).size ≤ n*n :=
    (Nat.size_le.mpr (supportDimension A w).lt_two_pow_self).trans (coordinateCount_le A w)
  have lookup := funext (MeasuredFallbackCoordinates.build_value A w flags exactFlags)
  have paid (cuts : List (StoredCorridorCutMask.Mask n)) (k : Nat) :
      (indexedTrial A w coordinates cuts k).2 ≤ (trial A w cuts k).2+
        MeasuredFallbackCoordinateReads.budget (supportDimension A w) (n*n) := by
    rw [indexedTrial_value A w coordinates cuts lookup k]
    exact Nat.add_le_add_left (MeasuredFallbackCoordinateReads.build_paid A w coordinates cuts k coordinateFits) _
  have capValue : BinaryArithmetic.value
      (MeasuredFallbackCheckedSupport.cap (MeasuredFallbackCheckedSupport.buildWithFlags A w).1).1 =
      endpointCap A w := MeasuredFallbackCheckedSupport.cap_value A w
  simp only [runWithIndexedCoordinates,runWithIndexedCoordinateFlags,runWithCoordinates,runWithCoordinateFlags,
    runPreparedWith,runPreparedWithSearch_eq,countedSearch,indexedTrialAllowance,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,capValue]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · rw [prepareCoordinates_value]
        let cuts := (MeasuredFallbackCutEnumeration.buildPreparedMasks A (ChargedEdgeThresholdDemands.demands A w).1
          (MeasuredFallbackCheckedSupport.buildWithFlags A w).1.zero).1
        exact counted_delta (prepareIndexedCoordinates A w flags exactFlags cuts).1 (trial A w cuts) _
          ((endpointCap A w).log2+1) 1 (endpointCap A w)
          (fun k => congrFun (prepareIndexedCoordinates_decision A w flags exactFlags cuts) k)
          (paid cuts)

theorem runWithIndexedCoordinates_trialWork_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (dimension : n ≤ 2^width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let cuts := RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w
    (runWithIndexedCoordinates A w).trialWork ≤ ((endpointCap A w).log2+1)*
      (perTrialBudget (supportDimension A w) cuts.length width+
        MeasuredFallbackCoordinateReads.budget (supportDimension A w) (n*n)) := by
  have same : (runWithCoordinates A w).trialWork = (runChecked A w).trialWork :=
    congrArg (fun (result : Nat × Nat × Nat) => result.2.2) (runWithCoordinates_shape A w)
  have baseline := runChecked_trialWork_paid A w positive dimension fit
  rw [← same] at baseline
  dsimp only
  rw [Nat.mul_add]
  exact (runWithIndexedCoordinates_trialWork_delta A w).trans (Nat.add_le_add_right baseline _)

def runWithSearchFlags
    (search : (Nat → Bool × Nat) → Nat → MeasuredFactorBisectionControl.Run) {n : Nat} (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  let bits := MeasuredFallbackCheckedSupport.cap support
  let limit := DirectNaturalView.decode bits.1
  runPreparedWithSearch A w support.zero limit.1 (support.work+bits.2+limit.2)
    (prepareIndexedCoordinates A w flags exactFlags) search

def runWithBinarySearchFlags {n : Nat} (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  runWithSearchFlags MeasuredFactorBisectionControl.search A w support flags exactFlags

def runWithBinarySearch {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithBinarySearchFlags A w stored.1 stored.2 (MeasuredFallbackCheckedSupport.flags_value A w)

private theorem preparedSearch_shape
    (search : (Nat → Bool × Nat) → Nat → MeasuredFactorBisectionControl.Run)
    (same : ∀ accept {hi}, 0 < hi →
      let result := search accept hi
      (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi)
    {n : Nat} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi supportWork : Nat) (prepareTrial : List (StoredCorridorCutMask.Mask n) → (Nat → Bool × Nat) × Nat) :
    let binary := runPreparedWithSearch A w zero hi supportWork prepareTrial search
    let old := runPreparedWith A w zero hi supportWork prepareTrial
    (binary.factor,binary.calls,binary.trialWork) = (old.factor,old.calls,old.trialWork) := by
  simp only [runPreparedWithSearch_eq,runPreparedWith,countedSearch]
  split
  · rfl
  · rename_i nonzero
    split
    · rfl
    · split
      · rfl
      · exact same _ (Nat.pos_of_ne_zero nonzero)

theorem runWithBinarySearch_shape {n : Nat} (A : Adjacency n) (w : Weights n) :
    let binary := runWithBinarySearch A w
    let old := runWithIndexedCoordinates A w
    (binary.factor,binary.calls,binary.trialWork) = (old.factor,old.calls,old.trialWork) :=
  preparedSearch_shape MeasuredFactorBisectionControl.search MeasuredFactorBisectionControl.search_value A w _ _ _ _

private theorem preparedSearch_setup_paid
    (search : (Nat → Bool × Nat) → Nat → MeasuredFactorBisectionControl.Run)
    (budget : Nat → Nat)
    (measured : ∀ accept {hi width}, 0 < hi → hi.size ≤ width → (search accept hi).controlWork ≤ budget width)
    {n width : Nat} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi supportWork : Nat) (prepareTrial : List (StoredCorridorCutMask.Mask n) → (Nat → Bool × Nat) × Nat)
    (fit : hi.size ≤ width) :
    (runPreparedWithSearch A w zero hi supportWork prepareTrial search).setup ≤
      (runPreparedWith A w zero hi supportWork prepareTrial).setup+budget width := by
  simp only [runPreparedWithSearch_eq,runPreparedWith,countedSearch,Nat.add_zero]
  split
  · exact Nat.le_add_right ..
  · rename_i nonzero
    split
    · exact Nat.le_add_right ..
    · split
      · exact Nat.le_add_right ..
      · exact Nat.add_le_add_left (measured _ (Nat.pos_of_ne_zero nonzero) fit) _

theorem checkedCapWidth {n : Nat} (A : Adjacency n) (w : Weights n) :
    (DirectNaturalView.decode
      (MeasuredFallbackCheckedSupport.cap (MeasuredFallbackCheckedSupport.buildWithFlags A w).1).1).1.size ≤ n := by
  have capValue : BinaryArithmetic.value
      (MeasuredFallbackCheckedSupport.cap (MeasuredFallbackCheckedSupport.buildWithFlags A w).1).1 =
      endpointCap A w := MeasuredFallbackCheckedSupport.cap_value A w
  have size : (endpointCap A w).size ≤ n :=
    (Nat.size_le.mpr (endpointCap A w).lt_two_pow_self).trans (RationalInstanceEdgeFactor.endpointCap_le_vertices A w)
  simpa only [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,capValue] using size

theorem runWithBinarySearch_setup_paid {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithBinarySearch A w).setup ≤
      (runWithIndexedCoordinates A w).setup+MeasuredFactorBisectionControl.searchBudget n := by
  exact preparedSearch_setup_paid MeasuredFactorBisectionControl.search MeasuredFactorBisectionControl.searchBudget
    MeasuredFactorBisectionControl.search_paid A w _ _ _ _ (checkedCapWidth A w)


/-- The checked factor search uses the addressed right shift at each
reached midpoint. All demand and feasibility branches are shared. -/
def runWithAddressedHalfFlags {n : Nat} (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  runWithSearchFlags MeasuredFactorBisectionControl.searchAddressedHalf A w support flags exactFlags

def runWithAddressedHalf {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithAddressedHalfFlags A w stored.1 stored.2
    (MeasuredFallbackCheckedSupport.flags_value A w)

theorem runWithAddressedHalf_shape {n : Nat} (A : Adjacency n) (w : Weights n) :
    let addressed := runWithAddressedHalf A w
    let prior := runWithBinarySearch A w
    (addressed.factor,addressed.calls,addressed.trialWork) =
      (prior.factor,prior.calls,prior.trialWork) := by
  have shape :
      let addressed := runWithAddressedHalf A w
      let indexed := runWithIndexedCoordinates A w
      (addressed.factor,addressed.calls,addressed.trialWork) = (indexed.factor,indexed.calls,indexed.trialWork) :=
    preparedSearch_shape MeasuredFactorBisectionControl.searchAddressedHalf
      MeasuredFactorBisectionControl.searchAddressedHalf_value A w _ _ _ _
  exact shape.trans (runWithBinarySearch_shape A w).symm

theorem runWithAddressedHalf_factor_exact {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithAddressedHalf A w).factor = RationalInstanceEdgeFactor.least A w :=
  calc
    _ = (runWithBinarySearch A w).factor := congrArg Prod.fst (runWithAddressedHalf_shape A w)
    _ = (runWithIndexedCoordinates A w).factor := congrArg Prod.fst (runWithBinarySearch_shape A w)
    _ = (runWithCoordinates A w).factor := congrArg Prod.fst (runWithIndexedCoordinates_decisions A w)
    _ = (runChecked A w).factor := congrArg Prod.fst (runWithCoordinates_shape A w)
    _ = _ := runChecked_factor_exact A w

theorem runWithAddressedHalf_setup_paid {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithAddressedHalf A w).setup ≤
      (runWithIndexedCoordinates A w).setup+MeasuredFactorBisectionControl.addressedSearchBudget n :=
  preparedSearch_setup_paid MeasuredFactorBisectionControl.searchAddressedHalf
    MeasuredFactorBisectionControl.addressedSearchBudget MeasuredFactorBisectionControl.searchAddressedHalf_paid
    A w _ _ _ _ (checkedCapWidth A w)


/-- Control for the reached bisection. Its exact oracle trials and
trial ledger are fixed, while the account for the control may change. -/
structure SearchControl where
  search : (Nat → Bool × Nat) → Nat → MeasuredFactorBisectionControl.Run
  budget : Nat → Nat
  value : ∀ accept {hi}, 0 < hi →
    let result := search accept hi
    (result.factor,result.trials,result.trialWork) = bisectCounted accept (hi.log2+1) 1 hi
  paid : ∀ accept {hi width}, 0 < hi → hi.size ≤ width → (search accept hi).controlWork ≤ budget width
  budget_mono : Monotone budget

def runWithControlFlags (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  runWithSearchFlags control.search A w support flags exactFlags

def runWithControl (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithControlFlags control A w stored.1 stored.2 (MeasuredFallbackCheckedSupport.flags_value A w)

theorem runWithControl_shape (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    let reached := runWithControl control A w
    let indexed := runWithIndexedCoordinates A w
    (reached.factor,reached.calls,reached.trialWork) = (indexed.factor,indexed.calls,indexed.trialWork) :=
  preparedSearch_shape control.search control.value A w _ _ _ _

theorem runWithControl_factor_exact (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithControl control A w).factor = RationalInstanceEdgeFactor.least A w :=
  calc
    _ = (runWithIndexedCoordinates A w).factor := congrArg Prod.fst (runWithControl_shape control A w)
    _ = (runWithCoordinates A w).factor := congrArg Prod.fst (runWithIndexedCoordinates_decisions A w)
    _ = (runChecked A w).factor := congrArg Prod.fst (runWithCoordinates_shape A w)
    _ = _ := runChecked_factor_exact A w

theorem runWithControl_setup_paid (control : SearchControl) {n : Nat} (A : Adjacency n) (w : Weights n) :
    (runWithControl control A w).setup ≤ (runWithIndexedCoordinates A w).setup+control.budget n :=
  preparedSearch_setup_paid control.search control.budget control.paid A w _ _ _ _ (checkedCapWidth A w)

def addressedHalfControl : SearchControl where
  search := MeasuredFactorBisectionControl.searchAddressedHalf
  budget := MeasuredFactorBisectionControl.addressedSearchBudget
  value := MeasuredFactorBisectionControl.searchAddressedHalf_value
  paid := MeasuredFactorBisectionControl.searchAddressedHalf_paid
  budget_mono := by
    intro _ _ h
    exact MeasuredFactorBisectionControl.addressedSearchBudget_mono h

def addressedArithmeticControl : SearchControl where
  search := MeasuredFactorBisectionControl.searchAddressedArithmetic
  budget := MeasuredFactorBisectionControl.addressedArithmeticBudget
  value := MeasuredFactorBisectionControl.searchAddressedArithmetic_value
  paid := MeasuredFactorBisectionControl.searchAddressedArithmetic_paid
  budget_mono := by
    intro _ _ h
    exact MeasuredFactorBisectionControl.addressedArithmeticBudget_mono h

def addressedStepControl : SearchControl where
  search := MeasuredFactorBisectionControl.searchAddressedStep
  budget := MeasuredFactorBisectionControl.addressedStepBudget
  value := MeasuredFactorBisectionControl.searchAddressedStep_value
  paid := MeasuredFactorBisectionControl.searchAddressedStep_paid
  budget_mono := by
    intro _ _ h
    exact MeasuredFactorBisectionControl.addressedStepBudget_mono h

end DirectedFlowCutGap.MeasuredFallbackFactorSearch
