import DirectedFlowCutGap.MachineNormalizedPivotElimination
import DirectedFlowCutGap.MeasuredRawFactorTrial

/-! Run a stored factor trial with addressed pivot signs, rational
normalization of projected rows, and the addressed terminal check. -/
namespace DirectedFlowCutGap.MachinePivotFactorTrial

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open BinaryRational (StoredBounded)

def trialUsing (arithmetic : MachinePivotElimination.Arithmetic) {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Bool × ℕ :=
  let stored := MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word
  let checked := MachinePivotElimination.infeasibleWith arithmetic m stored.rows
  (checked.1,stored.arithmeticWork+checked.2+stored.coordinateWork)

theorem trialUsing_value (arithmetic : MachinePivotElimination.Arithmetic) {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) :
    (trialUsing arithmetic A w coordinates cuts word).1 =
      (MeasuredBinaryElimination.solve m
        (MeasuredFallbackCoordinateReads.build A w coordinates cuts (value word)).rows).1.isNone :=
  (MachinePivotElimination.infeasibleWith_value arithmetic m _).trans
    (MeasuredRawFactorTrial.trial_value A w coordinates cuts word)

def budgetUsing (arithmetic : MachinePivotElimination.Arithmetic) (coordinates cuts width : ℕ) : ℕ :=
  MeasuredFallbackTrialRows.budgetUsing coordinates cuts width 7 +
    MachinePivotElimination.budgetWith arithmetic coordinates (coordinates+cuts) (MeasuredFallbackTrialRows.outputWidth width)

theorem trialUsing_paid (arithmetic : MachinePivotElimination.Arithmetic) {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) (positive : 1 ≤ width) (factorFit : word.length ≤ width)
    (indices : m.size ≤ indexWidth) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (trialUsing arithmetic A w coordinates cuts word).2 ≤ budgetUsing arithmetic m cuts.length width+
      MeasuredFallbackCoordinateReads.budget m indexWidth := by
  let stored := MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word
  let raw := MeasuredFallbackTrialRows.buildMasksWord A w coordinates.get cuts word
  have same : (stored.rows,stored.arithmeticWork) = raw :=
    MeasuredFallbackCoordinateReads.buildWord_value A w coordinates cuts word
  obtain ⟨widths,rowFee⟩ := MeasuredFallbackTrialRows.buildMasksWord_paid A w coordinates.get cuts word
    positive factorFit (fun i => fit (coordinates.get i))
  have shape : raw.1.length = m+cuts.length := MeasuredFallbackTrialRows.buildMasksWord_length A w _ _ word
  have nonzero : 1 ≤ MeasuredFallbackTrialRows.outputWidth width := by
    unfold MeasuredFallbackTrialRows.outputWidth
    omega
  have paid := MachinePivotElimination.infeasibleWith_paid arithmetic m nonzero raw.1 widths
  rw [shape] at paid
  have indexed := MeasuredFallbackCoordinateReads.buildWord_paid A w coordinates cuts word indices
  change stored.arithmeticWork+(MachinePivotElimination.infeasibleWith arithmetic m stored.rows).2+stored.coordinateWork ≤ _
  have rows : stored.rows = raw.1 := congrArg Prod.fst same
  have fees : stored.arithmeticWork = raw.2 := congrArg Prod.snd same
  rw [fees,rows]
  exact Nat.add_le_add (Nat.add_le_add rowFee paid) indexed

def trial {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) :=
  trialUsing MachineNormalizedPivotElimination.arithmetic A w coordinates cuts word

def budget (coordinates cuts width : ℕ) : ℕ :=
  budgetUsing MachineNormalizedPivotElimination.arithmetic coordinates cuts width

theorem trial_value {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) :
    (trial A w coordinates cuts word).1 =
      (MeasuredBinaryElimination.solve m
        (MeasuredFallbackCoordinateReads.build A w coordinates cuts (value word)).rows).1.isNone :=
  trialUsing_value MachineNormalizedPivotElimination.arithmetic A w coordinates cuts word

theorem trial_paid {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) (positive : 1 ≤ width) (factorFit : word.length ≤ width)
    (indices : m.size ≤ indexWidth) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (trial A w coordinates cuts word).2 ≤ budget m cuts.length width+
      MeasuredFallbackCoordinateReads.budget m indexWidth :=
  trialUsing_paid MachineNormalizedPivotElimination.arithmetic A w coordinates cuts word positive factorFit indices fit

end DirectedFlowCutGap.MachinePivotFactorTrial
