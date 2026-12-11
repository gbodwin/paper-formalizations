import DirectedFlowCutGap.MachineTerminalFactorTrial
import DirectedFlowCutGap.AddressedBisectionScheduler

/-! Use the addressed bisection controller on a supplied coordinate vector
and cut inventory. Project stored rows in each trial and check their terminal
signs through the addressed numerator reader. -/
namespace DirectedFlowCutGap.MachineTerminalFactorSearch

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open RationalInstanceEdgeFactor (bisectCounted)
open AddressedBisectionScheduler (Reply searchWords searchWordsBudget)
open MeasuredFactorBisectionControl (Run)

def referenceDecision {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (k : ℕ) : Bool :=
  (MeasuredBinaryElimination.solve m (MeasuredFallbackCoordinateReads.build A w coordinates cuts k).rows).1.isNone

private def respond {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Reply :=
  let reached := MachineTerminalFactorTrial.trial A w coordinates cuts word
  ⟨reached.1,reached.2,0⟩

def run {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (upper : Bits) : Option Run :=
  searchWords (respond A w coordinates cuts) upper

theorem run_value {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) {upper : Bits} (positive : 0 < value upper) :
    let reference := bisectCounted (fun k => (referenceDecision A w coordinates cuts k,0))
      ((value upper).log2+1) 1 (value upper)
    ∃ result, run A w coordinates cuts upper = some result ∧
      (result.factor,result.trials) = (reference.1,reference.2.1) := by
  obtain ⟨reached,found,decision,_⟩ := AddressedBisectionScheduler.searchWords_value
    (respond A w coordinates cuts) (fun k => (referenceDecision A w coordinates cuts k,0))
    (fun _ _ => True) trivial (fun {_ _ _ _} _ _ => trivial) positive
    (fun word _ => ⟨MachineTerminalFactorTrial.trial_value A w coordinates cuts word,trivial⟩)
  exact ⟨reached,found,decision⟩

def perTrial (dimension cuts width indexWidth : ℕ) : ℕ :=
  MachineTerminalFactorTrial.budget dimension cuts width+MeasuredFallbackCoordinateReads.budget dimension indexWidth

theorem run_paid {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) {upper : Bits} {result : Run}
    (positive : 0 < value upper) (widthPositive : 1 ≤ width) (fits : upper.length ≤ width)
    (indices : m.size ≤ indexWidth) (fields : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (found : run A w coordinates cuts upper = some result) :
    result.controlWork ≤ searchWordsBudget width ∧
      result.trialWork ≤ ((value upper).log2+1)*perTrial m cuts.length width indexWidth := by
  let maximumFee := perTrial m cuts.length width indexWidth
  let reference (k : ℕ) := (referenceDecision A w coordinates cuts k,maximumFee)
  have capWidth : (value upper).size ≤ width := (Nat.size_le.mpr (BinaryArithmetic.value_lt upper)).trans fits
  have replies (word : Bits) (inside : word.length ≤ (value upper).size) :
      (respond A w coordinates cuts word).accepted = (reference (value word)).1 ∧
      (respond A w coordinates cuts word).trialWork ≤ (reference (value word)).2 :=
    ⟨MachineTerminalFactorTrial.trial_value A w coordinates cuts word,
      MachineTerminalFactorTrial.trial_paid A w coordinates cuts word widthPositive (inside.trans capWidth) indices fields⟩
  obtain ⟨other,observed,_,fee⟩ := AddressedBisectionScheduler.searchWords_value
    (respond A w coordinates cuts) reference (· ≤ ·) (Nat.le_refl _) (fun x y => Nat.add_le_add x y) positive replies
  have identical : other = result := Option.some.inj (observed.symm.trans found)
  subst other
  refine ⟨AddressedBisectionScheduler.searchWords_paid (respond A w coordinates cuts) positive fits
    (fun _ _ => Nat.zero_le _) found,?_⟩
  exact fee.trans (RationalInstanceEdgeFactor.bisectCounted_paidWithin reference maximumFee (value upper)
    ((value upper).log2+1) 1 (value upper) le_rfl (fun _ _ => Nat.le_refl _))

end DirectedFlowCutGap.MachineTerminalFactorSearch
