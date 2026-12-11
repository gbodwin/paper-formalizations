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

def build {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : Nat) : Result m :=
  let stored := views coordinates
  let built := MeasuredFallbackTrialRows.buildMasks A w (fun i => (stored.get i).1) cuts factor
  ⟨built.1,built.2,fees stored⟩

theorem build_value {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : Nat) :
    let reached := build A w coordinates cuts factor
    (reached.rows,reached.arithmeticWork) =
      MeasuredFallbackTrialRows.buildMasks A w coordinates.get cuts factor := by
  have same : coordinate coordinates = coordinates.get := funext (coordinate_value coordinates)
  change MeasuredFallbackTrialRows.buildMasks A w (coordinate coordinates) cuts factor = _
  rw [same]

def budget (dimension width : Nat) : Nat := dimension*BinaryVectorAccess.budget width

theorem build_paid {n m width : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (factor : Nat) (dim : m.size ≤ width) :
    (build A w coordinates cuts factor).coordinateWork ≤ budget m width := by
  let work := (views coordinates).toList.map Prod.snd
  have count : work.length = m := by simp [work]
  have pay (fee : Nat) (member : fee ∈ work) : fee ≤ BinaryVectorAccess.budget width := by
    simp only [work,views,Vector.toList_ofFn,List.mem_map,List.mem_ofFn] at member
    obtain ⟨value,⟨index,rfl⟩,rfl⟩ := member
    exact BinaryVectorAccess.read_paid coordinates index dim
  have total := List.sum_le_length_nsmul work (BinaryVectorAccess.budget width) pay
  rw [count,nsmul_eq_mul] at total
  exact total

end DirectedFlowCutGap.MeasuredFallbackCoordinateReads
