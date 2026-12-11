import DirectedFlowCutGap.MachinePivotFactorTrial
import DirectedFlowCutGap.MachineTerminalFactorSearch

/-! Drive the addressed interval search with addressed projection signs and
normalization, preserving the original indexed trial decisions. -/
namespace DirectedFlowCutGap.MachinePivotFactorSearch

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open RationalInstanceEdgeFactor (bisectCounted)
open AddressedBisectionScheduler (Reply searchWords searchWordsBudget)
open MeasuredFactorBisectionControl (Run)
open MachineTerminalFactorSearch (referenceDecision)

private def respond (arithmetic : MachinePivotElimination.Arithmetic) {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Reply :=
  let reached := MachinePivotFactorTrial.trialUsing arithmetic A w coordinates cuts word
  ⟨reached.1,reached.2,0⟩

def runUsing (arithmetic : MachinePivotElimination.Arithmetic) {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (upper : Bits) : Option Run :=
  searchWords (respond arithmetic A w coordinates cuts) upper

theorem runUsing_value (arithmetic : MachinePivotElimination.Arithmetic) {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) {upper : Bits} (positive : 0 < value upper) :
    let reference := bisectCounted (fun k => (referenceDecision A w coordinates cuts k,0))
      ((value upper).log2+1) 1 (value upper)
    ∃ result, runUsing arithmetic A w coordinates cuts upper = some result ∧
      (result.factor,result.trials) = (reference.1,reference.2.1) := by
  obtain ⟨result,found,shape,_⟩ := AddressedBisectionScheduler.searchWords_value
    (respond arithmetic A w coordinates cuts) (fun k => (referenceDecision A w coordinates cuts k,0))
    (fun _ _ => True) trivial (fun {_ _ _ _} _ _ => trivial) positive
    (fun word _ => ⟨MachinePivotFactorTrial.trialUsing_value arithmetic A w coordinates cuts word,trivial⟩)
  exact ⟨result,found,shape⟩

def perTrialUsing (arithmetic : MachinePivotElimination.Arithmetic) (dimension cuts width indexWidth : ℕ) : ℕ :=
  MachinePivotFactorTrial.budgetUsing arithmetic dimension cuts width+MeasuredFallbackCoordinateReads.budget dimension indexWidth

theorem runUsing_paid (arithmetic : MachinePivotElimination.Arithmetic) {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) {upper : Bits} {result : Run}
    (positive : 0 < value upper) (widthPositive : 1 ≤ width) (fits : upper.length ≤ width)
    (indices : m.size ≤ indexWidth) (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (found : runUsing arithmetic A w coordinates cuts upper = some result) :
    result.controlWork ≤ searchWordsBudget width ∧
      result.trialWork ≤ ((value upper).log2+1)*perTrialUsing arithmetic m cuts.length width indexWidth := by
  let cap := perTrialUsing arithmetic m cuts.length width indexWidth
  let reference (k : ℕ) := (referenceDecision A w coordinates cuts k,cap)
  have capWidth : (value upper).size ≤ width := (Nat.size_le.mpr (BinaryArithmetic.value_lt upper)).trans fits
  have replies (word : Bits) (inside : word.length ≤ (value upper).size) :
      (respond arithmetic A w coordinates cuts word).accepted = (reference (value word)).1 ∧
        (respond arithmetic A w coordinates cuts word).trialWork ≤ (reference (value word)).2 :=
    ⟨MachinePivotFactorTrial.trialUsing_value arithmetic A w coordinates cuts word,
      MachinePivotFactorTrial.trialUsing_paid arithmetic A w coordinates cuts word widthPositive (inside.trans capWidth) indices fields⟩
  obtain ⟨other,observed,_,fee⟩ := AddressedBisectionScheduler.searchWords_value
    (respond arithmetic A w coordinates cuts) reference (· ≤ ·) (Nat.le_refl _) (fun a b => Nat.add_le_add a b) positive replies
  have identical : other = result := Option.some.inj (observed.symm.trans found)
  subst other
  refine ⟨AddressedBisectionScheduler.searchWords_paid (respond arithmetic A w coordinates cuts) positive fits
    (fun _ _ => Nat.zero_le _) found,?_⟩
  exact fee.trans (RationalInstanceEdgeFactor.bisectCounted_paidWithin reference cap (value upper)
    ((value upper).log2+1) 1 (value upper) le_rfl (fun _ _ => Nat.le_refl _))

def run {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (upper : Bits) :=
  runUsing MachineNormalizedPivotElimination.arithmetic A w coordinates cuts upper

def perTrial (dimension cuts width indexWidth : ℕ) : ℕ :=
  perTrialUsing MachineNormalizedPivotElimination.arithmetic dimension cuts width indexWidth

theorem run_value {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) {upper : Bits} (positive : 0 < value upper) :
    let reference := bisectCounted (fun k => (referenceDecision A w coordinates cuts k,0))
      ((value upper).log2+1) 1 (value upper)
    ∃ result, run A w coordinates cuts upper = some result ∧
      (result.factor,result.trials) = (reference.1,reference.2.1) :=
  runUsing_value MachineNormalizedPivotElimination.arithmetic A w coordinates cuts positive

theorem run_paid {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) {upper : Bits} {result : Run}
    (positive : 0 < value upper) (widthPositive : 1 ≤ width) (fits : upper.length ≤ width)
    (indices : m.size ≤ indexWidth) (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (found : run A w coordinates cuts upper = some result) :
    result.controlWork ≤ searchWordsBudget width ∧
      result.trialWork ≤ ((value upper).log2+1)*perTrial m cuts.length width indexWidth :=
  runUsing_paid MachineNormalizedPivotElimination.arithmetic A w coordinates cuts
    positive widthPositive fits indices fields found

end DirectedFlowCutGap.MachinePivotFactorSearch
