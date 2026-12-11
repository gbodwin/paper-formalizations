import DirectedFlowCutGap.MachineAddressedSignedFields
import DirectedFlowCutGap.MeasuredFallbackCoordinateReads
import DirectedFlowCutGap.MeasuredRawFactorTrial

/-! Use addressed scalar arithmetic both to assemble the stored trial
rows and to run their exact feasibility decision. -/
namespace DirectedFlowCutGap.MachineAddressedFactorTrial

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open BinaryRational (StoredBounded)

def arithmetic : MeasuredFallbackTrialRows.ScalarArithmetic where
  multiply := MachineAddressedSignedFields.multiply
  difference := MachineAddressedSignedFields.difference
  multiplyBudget := MachineAddressedSignedFields.multiplyBudget
  differenceBudget := MachineAddressedSignedFields.differenceBudget
  multiply_words := MachineAddressedSignedFields.multiply_words
  difference_words := MachineAddressedSignedFields.difference_words
  multiply_bounds := MachineAddressedSignedFields.multiply_bounds
  difference_bounds := MachineAddressedSignedFields.difference_bounds

private def build {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : MeasuredFallbackCoordinateReads.Result m :=
  MeasuredFallbackCoordinateReads.buildWordUsing arithmetic A w coordinates cuts word

private theorem build_words {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) :
    (build A w coordinates cuts word).rows = (MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word).rows := by
  have same := congrArg Prod.fst (MeasuredFallbackCoordinateReads.buildWordUsing_value arithmetic A w coordinates cuts word)
  have reference := congrArg Prod.fst (MeasuredFallbackCoordinateReads.buildWord_value A w coordinates cuts word)
  exact same.trans ((MeasuredFallbackTrialRows.buildMasksWordUsing_words arithmetic A w coordinates.get cuts word).trans reference.symm)

def trial {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Bool × ℕ :=
  let stored := build A w coordinates cuts word
  let checked := MachineAddressedProjectionRows.infeasible m stored.rows
  (checked.1,stored.arithmeticWork+checked.2+stored.coordinateWork)

theorem trial_value {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) :
    (trial A w coordinates cuts word).1 =
      (MeasuredBinaryElimination.solve m
        (MeasuredFallbackCoordinateReads.build A w coordinates cuts (value word)).rows).1.isNone := by
  change (MachineAddressedProjectionRows.infeasible m (build A w coordinates cuts word).rows).1 = _
  rw [MachineAddressedProjectionRows.infeasible_value,build_words]
  exact MeasuredRawFactorTrial.trial_value A w coordinates cuts word

def budget (coordinates cuts width : ℕ) : ℕ :=
  MeasuredFallbackTrialRows.buildMasksWordUsingBudget arithmetic coordinates cuts width+
    MachineAddressedProjectionRows.budget coordinates (coordinates+cuts) (MeasuredFallbackTrialRows.outputWidth width)

theorem trial_paid {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) (positive : 1 ≤ width) (factorFit : word.length ≤ width)
    (indices : m.size ≤ indexWidth) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (trial A w coordinates cuts word).2 ≤ budget m cuts.length width+
      MeasuredFallbackCoordinateReads.budget m indexWidth := by
  let stored := build A w coordinates cuts word
  let raw := MeasuredFallbackTrialRows.buildMasksWordUsing arithmetic A w coordinates.get cuts word
  have same : (stored.rows,stored.arithmeticWork) = raw :=
    MeasuredFallbackCoordinateReads.buildWordUsing_value arithmetic A w coordinates cuts word
  obtain ⟨fieldWidths,rowFee⟩ := MeasuredFallbackTrialRows.buildMasksWordUsing_paid arithmetic A w coordinates.get cuts word
    positive factorFit (fun i => fit (coordinates.get i))
  have count : raw.1.length = m+cuts.length := by
    change (MeasuredFallbackTrialRows.buildMasksWordUsing arithmetic A w coordinates.get cuts word).1.length = _
    rw [MeasuredFallbackTrialRows.buildMasksWordUsing_words]
    exact MeasuredFallbackTrialRows.buildMasksWord_length A w _ _ _
  have nonzero : 1 ≤ MeasuredFallbackTrialRows.outputWidth width := by
    unfold MeasuredFallbackTrialRows.outputWidth
    omega
  have projected := MachineAddressedProjectionRows.infeasible_paid m nonzero raw.1 fieldWidths
  rw [count] at projected
  have indexed := MeasuredFallbackCoordinateReads.buildWordUsing_paid arithmetic A w coordinates cuts word indices
  change stored.arithmeticWork+(MachineAddressedProjectionRows.infeasible m stored.rows).2+stored.coordinateWork ≤ _
  have rows : stored.rows = raw.1 := congrArg Prod.fst same
  have fee : stored.arithmeticWork = raw.2 := congrArg Prod.snd same
  rw [fee,rows]
  exact Nat.add_le_add (Nat.add_le_add rowFee projected) indexed

end DirectedFlowCutGap.MachineAddressedFactorTrial
