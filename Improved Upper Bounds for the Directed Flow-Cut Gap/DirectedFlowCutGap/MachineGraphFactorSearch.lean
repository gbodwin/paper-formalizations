import DirectedFlowCutGap.MachineTerminalFactorSearch
import DirectedFlowCutGap.MeasuredRawFactorSearch

/-! Build every part of the terminal factor query from the typed graph.
The exact support, demand checks, and exhaustive cut inventory are shared
with the indexed solver. The trial sign checks and search use addressed words. -/
namespace DirectedFlowCutGap.MachineGraphFactorSearch

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open MeasuredFallbackFactorSearch (Result prepareIndexedCoordinates runPreparedWithSearch)
open MeasuredFactorBisectionControl (Run)
open AddressedBisectionScheduler (searchWordsBudget)
open RationalInstanceEdgeFactor (supportDimension)
set_option maxRecDepth 4096

private def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) : (Bits → Option Run) × ℕ :=
  let indexed := MeasuredFallbackCoordinates.build A w flags exactFlags
  (MachineTerminalFactorSearch.run A w indexed.1 cuts,indexed.2)

private def execute (prepared : Bits → Option Run) (hi : ℕ) : Run :=
  (prepared hi.bits).getD ⟨0,0,0,0⟩

set_option maxHeartbeats 800000 in
private theorem execute_shape {n : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) {hi : ℕ} (positive : 0 < hi) :
    let actual := execute (prepare A w flags exactFlags cuts).1 hi
    let old := MeasuredFactorBisectionControl.search (prepareIndexedCoordinates A w flags exactFlags cuts).1 hi
    (actual.factor,actual.trials) = (old.factor,old.trials) := by
  let coordinates := (MeasuredFallbackCoordinates.build A w flags exactFlags).1
  have pos : 0 < value hi.bits := by rw [BinaryArithmetic.value_bits]; exact positive
  obtain ⟨result,reached,shape⟩ := MachineTerminalFactorSearch.run_value A w coordinates cuts pos
  rw [BinaryArithmetic.value_bits] at shape
  have reference := congrArg (fun counts : ℕ × ℕ × ℕ => (counts.1,counts.2.1))
    (MeasuredFactorBisectionControl.search_value (prepareIndexedCoordinates A w flags exactFlags cuts).1 positive)
  dsimp only at reference
  have choices :
      (fun k => (MachineTerminalFactorSearch.referenceDecision A w coordinates cuts k,0).1) =
        fun k => ((prepareIndexedCoordinates A w flags exactFlags cuts).1 k).1 := rfl
  rw [RationalInstanceEdgeFactor.bisectCounted_value,choices] at shape
  have prior := RationalInstanceEdgeFactor.bisectCounted_value
    (prepareIndexedCoordinates A w flags exactFlags cuts).1 (hi.log2+1) 1 hi
  rw [prior] at reference
  have executed : execute (prepare A w flags exactFlags cuts).1 hi = result := by
    change (MachineTerminalFactorSearch.run A w coordinates cuts hi.bits).getD _ = result
    rw [reached]
    rfl
  exact (congrArg (fun run => (run.factor,run.trials)) executed).trans (shape.trans reference.symm)

def runWithFlags {n : ℕ} (A : Adjacency n) (w : Weights n) (support : MeasuredFallbackCheckedSupport.Data n)
    (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  let bits := MeasuredFallbackCheckedSupport.cap support
  let limit := DirectNaturalView.decode bits.1
  runPreparedWithSearch A w support.zero limit.1 (support.work+bits.2+limit.2)
    (prepare A w flags exactFlags) execute

def run {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  let support := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithFlags A w support.1 support.2 (MeasuredFallbackCheckedSupport.flags_value A w)

set_option maxHeartbeats 800000 in
private theorem prepared_shape {n : ℕ} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi setup : ℕ) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) :
    let actual := runPreparedWithSearch A w zero hi setup (prepare A w flags exactFlags) execute
    let prior := runPreparedWithSearch A w zero hi setup (prepareIndexedCoordinates A w flags exactFlags)
      MeasuredFactorBisectionControl.search
    (actual.factor,actual.calls) = (prior.factor,prior.calls) := by
  simp only [MeasuredFallbackFactorSearch.runPreparedWithSearch_eq]
  split
  · rfl
  · rename_i nonzero
    split
    · rfl
    · split
      · rfl
      · exact execute_shape A w _ _ _ (Nat.pos_of_ne_zero nonzero)

theorem run_shape {n : ℕ} (A : Adjacency n) (w : Weights n) :
    ((run A w).factor,(run A w).calls) =
      ((MeasuredFallbackFactorSearch.runWithBinarySearch A w).factor,
        (MeasuredFallbackFactorSearch.runWithBinarySearch A w).calls) :=
  prepared_shape A w _ _ _ _ (MeasuredFallbackCheckedSupport.flags_value A w)

theorem run_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).factor = RationalInstanceEdgeFactor.least A w := by
  have measured := MeasuredRawFactorSearch.runWithOracle_shape MeasuredRawFactorSearch.decisionOnly A w
  have exact := MeasuredRawFactorSearch.runWithOracle_factor_exact MeasuredRawFactorSearch.decisionOnly A w
  exact (congrArg Prod.fst (run_shape A w)).trans ((congrArg Prod.fst measured).symm.trans exact)

private theorem execute_paid {n width indexWidth : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) {hi : ℕ} (positive : 0 < hi) (widthPositive : 1 ≤ width) (fits : hi.size ≤ width)
    (indices : (supportDimension A w).size ≤ indexWidth) (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let result := execute (prepare A w flags exactFlags cuts).1 hi
    result.controlWork ≤ searchWordsBudget width ∧
    result.trialWork ≤ (hi.log2+1)*MachineTerminalFactorSearch.perTrial (supportDimension A w) cuts.length width indexWidth := by
  let coordinates := (MeasuredFallbackCoordinates.build A w flags exactFlags).1
  have cap : 0 < value hi.bits := by rw [BinaryArithmetic.value_bits]; exact positive
  have capLength : hi.bits.length ≤ width := by rw [Nat.size_eq_bits_len]; exact fits
  obtain ⟨result,reached,_⟩ := MachineTerminalFactorSearch.run_value A w coordinates cuts cap
  have bound := MachineTerminalFactorSearch.run_paid A w coordinates cuts cap widthPositive capLength indices fields reached
  rw [BinaryArithmetic.value_bits] at bound
  change (let out := (MachineTerminalFactorSearch.run A w coordinates cuts hi.bits).getD ⟨0,0,0,0⟩
    ; out.controlWork ≤ _ ∧ out.trialWork ≤ _)
  simp only [reached,Option.getD_some]
  exact bound

/-- The trial allowance uses the actual exhaustive inventory length and
the original indexed support dimension. An early return performs no trials. -/
def trialBudgetWith {n : ℕ} (A : Adjacency n) (w : Weights n)
    (zero : Finset (Edge n)) (hi width indexWidth : ℕ) : ℕ :=
  let demands := (ChargedEdgeThresholdDemands.demands A w).1
  let cuts := (MeasuredFallbackCutEnumeration.buildPreparedMasks A demands zero).1
  (hi.log2+1)*MachineTerminalFactorSearch.perTrial (supportDimension A w) cuts.length width indexWidth

def trialBudget {n : ℕ} (A : Adjacency n) (w : Weights n) (width indexWidth : ℕ) : ℕ :=
  let support := (MeasuredFallbackCheckedSupport.buildWithFlags A w).1
  let cap := (DirectNaturalView.decode (MeasuredFallbackCheckedSupport.cap support).1).1
  trialBudgetWith A w support.zero cap width indexWidth

set_option maxHeartbeats 800000 in
private theorem prepared_trial_paid {n width indexWidth : ℕ} (A : Adjacency n) (w : Weights n) (zero : Finset (Edge n))
    (hi setup : ℕ) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (widthPositive : 1 ≤ width) (fits : hi.size ≤ width) (indices : (supportDimension A w).size ≤ indexWidth)
    (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runPreparedWithSearch A w zero hi setup (prepare A w flags exactFlags) execute).trialWork ≤
      trialBudgetWith A w zero hi width indexWidth := by
  simp only [MeasuredFallbackFactorSearch.runPreparedWithSearch_eq]
  split
  · exact Nat.zero_le _
  · rename_i nonzero
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact (execute_paid A w flags exactFlags _ (Nat.pos_of_ne_zero nonzero) widthPositive fits indices fields).2

theorem run_trial_paid {n width indexWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (widthPositive : 1 ≤ width) (dimensions : n ≤ width) (indices : (supportDimension A w).size ≤ indexWidth)
    (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w).trialWork ≤ trialBudget A w width indexWidth :=
  prepared_trial_paid A w _ _ _ _ (MeasuredFallbackCheckedSupport.flags_value A w) widthPositive
    ((MeasuredFallbackFactorSearch.checkedCapWidth A w).trans dimensions) indices fields

set_option maxHeartbeats 800000 in
private theorem prepared_setup_paid {n width indexWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (zero : Finset (Edge n)) (hi setup : ℕ) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (widthPositive : 1 ≤ width) (fits : hi.size ≤ width) (indices : (supportDimension A w).size ≤ indexWidth)
    (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let actual := runPreparedWithSearch A w zero hi setup (prepare A w flags exactFlags) execute
    let prior := runPreparedWithSearch A w zero hi setup (prepareIndexedCoordinates A w flags exactFlags)
      MeasuredFactorBisectionControl.search
    actual.setup ≤ prior.setup+searchWordsBudget width := by
  simp only [MeasuredFallbackFactorSearch.runPreparedWithSearch_eq]
  split
  · exact Nat.le_add_right ..
  · rename_i nonzero
    split
    · exact Nat.le_add_right ..
    · split
      · exact Nat.le_add_right ..
      · let cuts := (MeasuredFallbackCutEnumeration.buildPreparedMasks A (ChargedEdgeThresholdDemands.demands A w).1 zero).1
        have fee := (execute_paid A w flags exactFlags cuts (Nat.pos_of_ne_zero nonzero)
          widthPositive fits indices fields).1
        have same : (prepare A w flags exactFlags cuts).2 = (prepareIndexedCoordinates A w flags exactFlags cuts).2 := rfl
        change _ + (prepare A w flags exactFlags cuts).2 + (execute (prepare A w flags exactFlags cuts).1 hi).controlWork ≤
          _ + (prepareIndexedCoordinates A w flags exactFlags cuts).2 +
            (MeasuredFactorBisectionControl.search (prepareIndexedCoordinates A w flags exactFlags cuts).1 hi).controlWork +
            searchWordsBudget width
        rw [same]
        omega

theorem run_setup_paid {n width indexWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (widthPositive : 1 ≤ width) (dimensions : n ≤ width) (indices : (supportDimension A w).size ≤ indexWidth)
    (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w).setup ≤ (MeasuredFallbackFactorSearch.runWithBinarySearch A w).setup+searchWordsBudget width :=
  prepared_setup_paid A w _ _ _ _ (MeasuredFallbackCheckedSupport.flags_value A w) widthPositive
    ((MeasuredFallbackFactorSearch.checkedCapWidth A w).trans dimensions) indices fields

end DirectedFlowCutGap.MachineGraphFactorSearch
