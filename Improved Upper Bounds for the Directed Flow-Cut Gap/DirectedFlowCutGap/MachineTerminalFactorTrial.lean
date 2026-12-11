import DirectedFlowCutGap.MachineTerminalElimination
import DirectedFlowCutGap.MeasuredRawFactorTrial

/-! Assemble the original binary factor trial rows and run the decision
solver with an addressed sign check at its terminal dimension. -/
namespace DirectedFlowCutGap.MachineTerminalFactorTrial

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open BinaryRational (StoredBounded)

def trial {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Bool × ℕ :=
  let stored := MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word
  let checked := MachineTerminalElimination.infeasible m stored.rows
  (checked.1,stored.arithmeticWork+checked.2+stored.coordinateWork)

theorem trial_value {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) :
    (trial A w coordinates cuts word).1 =
      (MeasuredBinaryElimination.solve m
        (MeasuredFallbackCoordinateReads.build A w coordinates cuts (value word)).rows).1.isNone :=
  (MachineTerminalElimination.infeasible_value m _).trans
    (MeasuredRawFactorTrial.trial_value A w coordinates cuts word)

def budget (coordinates cuts width : ℕ) : ℕ :=
  MeasuredFallbackTrialRows.budgetUsing coordinates cuts width 7 +
    MeasuredBinaryElimination.decisionBudgetWithTerminal MachineSignedRationalCompare.signBudget
      coordinates (coordinates+cuts) (MeasuredFallbackTrialRows.outputWidth width)

theorem trial_paid {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) (positive : 1 ≤ width) (factorFit : word.length ≤ width)
    (indices : m.size ≤ indexWidth) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (trial A w coordinates cuts word).2 ≤ budget m cuts.length width+
      MeasuredFallbackCoordinateReads.budget m indexWidth := by
  let stored := MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word
  let raw := MeasuredFallbackTrialRows.buildMasksWord A w coordinates.get cuts word
  have exact : (stored.rows,stored.arithmeticWork) = raw :=
    MeasuredFallbackCoordinateReads.buildWord_value A w coordinates cuts word
  obtain ⟨fields,fee⟩ := MeasuredFallbackTrialRows.buildMasksWord_paid A w coordinates.get cuts word
    positive factorFit (fun i => fit (coordinates.get i))
  have shape : raw.1.length = m+cuts.length := MeasuredFallbackTrialRows.buildMasksWord_length A w _ _ word
  have nonzero : 1 ≤ MeasuredFallbackTrialRows.outputWidth width := by
    unfold MeasuredFallbackTrialRows.outputWidth
    omega
  have eliminated := MachineTerminalElimination.infeasible_paid m nonzero raw.1 fields
  rw [shape] at eliminated
  have indexed := MeasuredFallbackCoordinateReads.buildWord_paid A w coordinates cuts word indices
  change stored.arithmeticWork+(MachineTerminalElimination.infeasible m stored.rows).2+stored.coordinateWork ≤ _
  have rows : stored.rows = raw.1 := congrArg Prod.fst exact
  have arithmetic : stored.arithmeticWork = raw.2 := congrArg Prod.snd exact
  rw [arithmetic,rows]
  exact Nat.add_le_add (Nat.add_le_add fee eliminated) indexed

end DirectedFlowCutGap.MachineTerminalFactorTrial
