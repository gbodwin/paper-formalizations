import DirectedFlowCutGap.MeasuredFallbackTrialRows
import DirectedFlowCutGap.BinaryVectorAccess

/-! Check the binary address of each stored coordinate reached in a trial.
Keep the recorded index work separate from its unchanged signed rows. -/
namespace DirectedFlowCutGap.MeasuredFallbackCoordinateReads

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open MeasuredRationalRows (Row)
open StoredCorridorCutMask (Mask)

structure Result (m : Nat) where
  rows : List (Row m)
  arithmeticWork : Nat
  coordinateWork : Nat

private def views {n m : Nat} (coordinates : Vector (Edge n) m) : Vector (Edge n × Nat) m :=
  Vector.ofFn (BinaryVectorAccess.read coordinates)

private def coordinate {n m : Nat} (coordinates : Vector (Edge n) m) (i : Fin m) : Edge n :=
  ((views coordinates).get i).1

private theorem coordinate_value {n m : Nat} (coordinates : Vector (Edge n) m) (i : Fin m) :
    coordinate coordinates i = coordinates.get i := by
  change (views coordinates)[i.val].1 = _
  simp only [views,Vector.getElem_ofFn,BinaryVectorAccess.read_value]
  rfl

private def fees {n m : Nat} (stored : Vector (Edge n × Nat) m) : Nat :=
  (stored.toList.map Prod.snd).sum


private def buildUsing {n m : Nat} (coordinates : Vector (Edge n) m)
    (rows : (Fin m → Edge n) → List (Row m) × Nat) : Result m :=
  let stored := views coordinates
  let built := rows (fun i => (stored.get i).1)
  ⟨built.1,built.2,fees stored⟩

def build {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : Nat) : Result m :=
  buildUsing coordinates (fun coords => MeasuredFallbackTrialRows.buildMasks A w coords cuts factor)

def buildWord {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) : Result m :=
  buildUsing coordinates (fun coords => MeasuredFallbackTrialRows.buildMasksWord A w coords cuts factor)

private theorem buildUsing_value {n m : Nat} (coordinates : Vector (Edge n) m)
    (rows : (Fin m → Edge n) → List (Row m) × Nat) :
    let reached := buildUsing coordinates rows
    (reached.rows,reached.arithmeticWork) = rows coordinates.get := by
  have same : coordinate coordinates = coordinates.get := funext (coordinate_value coordinates)
  change rows (coordinate coordinates) = _
  rw [same]

theorem build_value {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : Nat) :
    let reached := build A w coordinates cuts factor
    (reached.rows,reached.arithmeticWork) =
      MeasuredFallbackTrialRows.buildMasks A w coordinates.get cuts factor :=
  buildUsing_value coordinates _

theorem buildWord_value {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) :
    let reached := buildWord A w coordinates cuts factor
    (reached.rows,reached.arithmeticWork) =
      MeasuredFallbackTrialRows.buildMasksWord A w coordinates.get cuts factor :=
  buildUsing_value coordinates _

def budget (dimension width : Nat) : Nat := dimension*BinaryVectorAccess.budget width

private theorem views_paid {n m width : Nat} (coordinates : Vector (Edge n) m)
    (dim : m.size ≤ width) : fees (views coordinates) ≤ budget m width := by
  let work := (views coordinates).toList.map Prod.snd
  have count : work.length = m := by simp [work]
  have pay (fee : Nat) (member : fee ∈ work) : fee ≤ BinaryVectorAccess.budget width := by
    simp only [work,views,Vector.toList_ofFn,List.mem_map,List.mem_ofFn] at member
    obtain ⟨value,⟨index,rfl⟩,rfl⟩ := member
    exact BinaryVectorAccess.read_paid coordinates index dim
  have total := List.sum_le_length_nsmul work (BinaryVectorAccess.budget width) pay
  rw [count,nsmul_eq_mul] at total
  exact total

theorem build_paid {n m width : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : Nat) (dim : m.size ≤ width) :
    (build A w coordinates cuts factor).coordinateWork ≤ budget m width :=
  views_paid coordinates dim

theorem buildWord_paid {n m width : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) (dim : m.size ≤ width) :
    (buildWord A w coordinates cuts factor).coordinateWork ≤ budget m width :=
  views_paid coordinates dim

/-- Use the checked coordinate vector with an exact raw-word row kernel. -/
def buildWordUsing {n m : ℕ} (arithmetic : MeasuredFallbackTrialRows.ScalarArithmetic)
    (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) : Result m :=
  buildUsing coordinates (fun coords => MeasuredFallbackTrialRows.buildMasksWordUsing arithmetic A w coords cuts factor)

theorem buildWordUsing_value {n m : ℕ} (arithmetic : MeasuredFallbackTrialRows.ScalarArithmetic)
    (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) :
    let reached := buildWordUsing arithmetic A w coordinates cuts factor
    (reached.rows,reached.arithmeticWork) =
      MeasuredFallbackTrialRows.buildMasksWordUsing arithmetic A w coordinates.get cuts factor :=
  buildUsing_value coordinates _

theorem buildWordUsing_paid {n m width : ℕ} (arithmetic : MeasuredFallbackTrialRows.ScalarArithmetic)
    (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) (dim : m.size ≤ width) :
    (buildWordUsing arithmetic A w coordinates cuts factor).coordinateWork ≤ budget m width :=
  views_paid coordinates dim

def buildWordWithAccess {n m : ℕ} (arithmetic : MeasuredFallbackTrialRows.ScalarArithmetic)
    {A : Adjacency n} {w : Weights n} (access : MeasuredFallbackTrialRows.Access A w)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) : Result m :=
  buildUsing coordinates (fun coords => MeasuredFallbackTrialRows.buildMasksWordWithAccess arithmetic access coords cuts factor)

theorem buildWordWithAccess_value {n m : ℕ} (arithmetic : MeasuredFallbackTrialRows.ScalarArithmetic)
    {A : Adjacency n} {w : Weights n} (access : MeasuredFallbackTrialRows.Access A w)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) :
    let reached := buildWordWithAccess arithmetic access coordinates cuts factor
    (reached.rows,reached.arithmeticWork) =
      MeasuredFallbackTrialRows.buildMasksWordWithAccess arithmetic access coordinates.get cuts factor :=
  buildUsing_value coordinates _

theorem buildWordWithAccess_paid {n m width : ℕ} (arithmetic : MeasuredFallbackTrialRows.ScalarArithmetic)
    {A : Adjacency n} {w : Weights n} (access : MeasuredFallbackTrialRows.Access A w)
    (coordinates : Vector (Edge n) m) (cuts : List (Mask n)) (factor : BinaryArithmetic.Bits) (fits : m.size ≤ width) :
    (buildWordWithAccess arithmetic access coordinates cuts factor).coordinateWork ≤ budget m width :=
  views_paid coordinates fits

end DirectedFlowCutGap.MeasuredFallbackCoordinateReads
