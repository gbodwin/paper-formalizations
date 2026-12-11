import DirectedFlowCutGap.MeasuredFallbackCoordinateReads
import DirectedFlowCutGap.MeasuredFallbackFactorSearch

/-! Feed a binary trial multiplier to the existing signed-row oracle.
The input word is used directly as the factor numerator. -/
namespace DirectedFlowCutGap.MeasuredRawFactorTrial

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open BinaryRational (StoredBounded)
open MeasuredRationalRows (Row)

def trial {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Bool × ℕ :=
  let stored := MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word
  let solved := MeasuredBinaryElimination.solve m stored.rows
  (solved.1.isNone,stored.arithmeticWork+solved.2+stored.coordinateWork)

theorem trial_value {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) :
    (trial A w coordinates cuts word).1 =
      (MeasuredBinaryElimination.solve m
        (MeasuredFallbackCoordinateReads.build A w coordinates cuts (value word)).rows).1.isNone := by
  have raw : (MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word).rows =
      (MeasuredFallbackTrialRows.buildMasksWord A w coordinates.get cuts word).1 :=
    congrArg Prod.fst (MeasuredFallbackCoordinateReads.buildWord_value A w coordinates cuts word)
  have typed : (MeasuredFallbackCoordinateReads.build A w coordinates cuts (value word)).rows =
      (MeasuredFallbackTrialRows.buildMasks A w coordinates.get cuts (value word)).1 :=
    congrArg Prod.fst (MeasuredFallbackCoordinateReads.build_value A w coordinates cuts (value word))
  change (MeasuredBinaryElimination.solve m (MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word).rows).1.isNone = _
  rw [raw,typed,MeasuredBinaryElimination.solve_value,MeasuredBinaryElimination.solve_value,
    MeasuredFallbackTrialRows.buildMasksWord_value]

theorem trial_paid {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) (positive : 1 ≤ width) (factorFit : word.length ≤ width)
    (indices : m.size ≤ indexWidth) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (trial A w coordinates cuts word).2 ≤ MeasuredFallbackFactorSearch.perTrialBudget m cuts.length width+
      MeasuredFallbackCoordinateReads.budget m indexWidth := by
  let stored := MeasuredFallbackCoordinateReads.buildWord A w coordinates cuts word
  let raw := MeasuredFallbackTrialRows.buildMasksWord A w coordinates.get cuts word
  have exact : (stored.rows,stored.arithmeticWork) = raw :=
    MeasuredFallbackCoordinateReads.buildWord_value A w coordinates cuts word
  obtain ⟨fields,fee⟩ := MeasuredFallbackTrialRows.buildMasksWord_paid A w coordinates.get cuts word
    positive factorFit (fun i => fit (coordinates.get i))
  have shape : raw.1.length = m+cuts.length := MeasuredFallbackTrialRows.buildMasksWord_length A w _ _
    word
  have nonzero : 1 ≤ MeasuredFallbackTrialRows.outputWidth width := by
    unfold MeasuredFallbackTrialRows.outputWidth
    omega
  have eliminated := MeasuredBinaryElimination.solve_paid m nonzero raw.1 fields
  rw [shape] at eliminated
  have indexed := MeasuredFallbackCoordinateReads.buildWord_paid A w coordinates cuts word indices
  change stored.arithmeticWork+(MeasuredBinaryElimination.solve m stored.rows).2+stored.coordinateWork ≤ _
  have rows : stored.rows = raw.1 := congrArg Prod.fst exact
  have arithmetic : stored.arithmeticWork = raw.2 := congrArg Prod.snd exact
  rw [arithmetic,rows]
  exact Nat.add_le_add (Nat.add_le_add fee eliminated) indexed

end DirectedFlowCutGap.MeasuredRawFactorTrial
