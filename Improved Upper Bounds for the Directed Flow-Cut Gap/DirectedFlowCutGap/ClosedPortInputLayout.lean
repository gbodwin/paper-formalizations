import DirectedFlowCutGap.BinaryPortLabel
import DirectedFlowCutGap.ClosedBooleanMatrix
import DirectedFlowCutGap.ClosedFlagVector
import DirectedFlowCutGap.BinaryArrayBatch
import DirectedFlowCutGap.BinaryEdgeGadget

/-! Construct the port adjacency and removal mask from retained original
fields. Binary label decoding and the reached fields are charged in place. -/
namespace DirectedFlowCutGap.ClosedPortInputLayout

open Polynomial
open EncodedPortPreparation (Port decodePort portAdj)
open BinaryPortLabel (Bounds)
open EncodedUnitCostReplication (Input)
open EncodedSequenceAccess (Value)
open RetainedGridState (Flags PairFlags)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childBudget_le childCeiling)

private def arc {n : ℕ} (original : Value) : Port n → Port n → Bool × ℕ
  | .inl u,.inl v
  | .inr (.inl u),.inl v
  | .inl u,.inr (.inr v) => ClosedBooleanMatrix.read original u v
  | .inr (.inl u),.inr (.inr v) =>
    let same := BinaryEdgeGadget.equalNatural u.val v.val
    let found := ClosedBooleanMatrix.read original u v
    (same.1 || found.1,same.2+found.2+6)
  | _,_ => (false,4)

private theorem arc_value {n : ℕ} (D : Input n) (u v : Port n) :
    (arc (ClosedBooleanMatrix.encode D.adjacency).1 u v).1=portAdj D u v := by
  have equal (s t : Fin n) : (BinaryEdgeGadget.equalNatural s.val t.val).1=decide (s=t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BinaryEdgeGadget.equalNatural_value,decide_eq_true_eq,Fin.val_inj]
  rcases u with u | u <;> rcases v with v | v
  · simp only [arc,portAdj,ClosedBooleanMatrix.read_value]
  · cases v <;> simp only [arc,portAdj,ClosedBooleanMatrix.read_value]
  · cases u <;> simp only [arc,portAdj,ClosedBooleanMatrix.read_value]
  · cases u <;> cases v <;> simp only [arc,portAdj,ClosedBooleanMatrix.read_value,equal]

private def arcBudget {R : Type*} [Semiring R] (n : R) : R :=
  ClosedBooleanMatrix.readBudget n+64*(n+1)^2+6

private theorem arc_paid {n : ℕ} (D : Input n) (u v : Port n) :
    (arc (ClosedBooleanMatrix.encode D.adjacency).1 u v).2 ≤ arcBudget n := by
  have plain (s t : Fin n) :
      (ClosedBooleanMatrix.read (ClosedBooleanMatrix.encode D.adjacency).1 s t).2 ≤ arcBudget n :=
    (ClosedBooleanMatrix.read_paid _ s t).trans (by unfold arcBudget; omega)
  have shifted (s t : Fin n) :
      (BinaryEdgeGadget.equalNatural s.val t.val).2+
        (ClosedBooleanMatrix.read (ClosedBooleanMatrix.encode D.adjacency).1 s t).2+6 ≤ arcBudget n := by
    have eq := BinaryEdgeGadget.equalNatural_paid s.isLt.le t.isLt.le
    have read := ClosedBooleanMatrix.read_paid D.adjacency s t
    unfold arcBudget
    omega
  have empty : 4 ≤ arcBudget n := by unfold arcBudget; omega
  rcases u with u | u <;> rcases v with v | v
  · exact plain _ _
  · cases v with
    | inl v => exact empty
    | inr v => exact plain _ _
  · cases u with
    | inl u => exact plain _ _
    | inr u => exact empty
  · cases u with
    | inl u => cases v with
      | inl v => exact empty
      | inr v => exact shifted _ _
    | inr u => cases v <;> exact empty

private def cell {n : ℕ} (P : Bounds n) (stored : Value) (s t : Fin (3*n)) : Bool × ℕ :=
  let u := BinaryPortLabel.decode P s
  let v := BinaryPortLabel.decode P t
  let connected := arc stored u.1 v.1
  (connected.1,u.2+v.2+connected.2+4)

private def cellBudget {R : Type*} [Semiring R] (n : R) : R :=
  2*BinaryPortLabel.decodeBudget n+arcBudget n+4

private theorem cell_paid {n : ℕ} (P : Bounds n) (D : Input n) (s t : Fin (3*n))
    (first : P.first.length ≤ 3*n) (second : P.second.length ≤ 3*n) :
    (cell P (ClosedBooleanMatrix.encode D.adjacency).1 s t).2 ≤ cellBudget n := by
  have left := BinaryPortLabel.decode_paid P s first second
  have right := BinaryPortLabel.decode_paid P t first second
  have connect := arc_paid D (BinaryPortLabel.decode P s).1 (BinaryPortLabel.decode P t).1
  unfold cellBudget
  change (BinaryPortLabel.decode P s).2+(BinaryPortLabel.decode P t).2+_+4 ≤ _
  omega

private def row {n : ℕ} (P : Bounds n) (stored : Value) (s : Fin (3*n)) :
    (Vector Bool (3*n) × ℕ) × ℕ :=
  runWithChildWork fun t => let r := cell P stored s t; ((r.1,0),r.2)

private def matrix {n : ℕ} (P : Bounds n) (stored : Value) : PairFlags (3*n) × ℕ :=
  let rows := runWithChildWork fun s => let r := row P stored s; ((r.1.1,0),r.2)
  (rows.1.1,rows.2)

private def matrixBudget {R : Type*} [Semiring R] (n : R) : R :=
  childCeiling (3*n) 0 (childCeiling (3*n) 0 (cellBudget n))

private theorem matrix_paid {n : ℕ} (P : Bounds n) (D : Input n)
    (first : P.first.length ≤ 3*n) (second : P.second.length ≤ 3*n) :
    (matrix P (ClosedBooleanMatrix.encode D.adjacency).1).2 ≤ matrixBudget n := by
  let stored := (ClosedBooleanMatrix.encode D.adjacency).1
  have paid (s : Fin (3*n)) : (row P stored s).2 ≤ childCeiling (3*n) 0 (cellBudget n) :=
    (runWithChildWork_paid _ (fun _ => le_refl 0) (fun t => cell_paid P D s t first second)).trans
      (childBudget_le _ _ _)
  let each (s : Fin (3*n)) : (Vector Bool (3*n) × ℕ) × ℕ :=
    let r := row P stored s
    ((r.1.1,0),r.2)
  exact (runWithChildWork_paid each (fun _ => le_refl 0) paid).trans (childBudget_le _ _ _)

private def removed {n : ℕ} (P : Bounds n) (flags : Value) (s : Fin (3*n)) : Bool × ℕ :=
  let source := BinaryPortLabel.decode P s
  match source.1 with
  | .inl base =>
    let r := ClosedFlagVector.read flags base
    (r.1,source.2+r.2+4)
  | .inr _ => (false,source.2+4)

private theorem removed_value {n : ℕ} (P : Bounds n) (low : Flags n) (s : Fin (3*n)) :
    (removed P (ClosedFlagVector.encode low).1 s).1 =
      (match decodePort s with | .inl v => low[v.val] | .inr _ => false) := by
  unfold removed
  dsimp only
  rw [BinaryPortLabel.decode_value_eq]
  cases decodePort s <;> simp only [ClosedFlagVector.read_value]

private theorem removed_paid {n : ℕ} (P : Bounds n) (low : Flags n) (s : Fin (3*n))
    (first : P.first.length ≤ 3*n) (second : P.second.length ≤ 3*n) :
    (removed P (ClosedFlagVector.encode low).1 s).2 ≤ BinaryPortLabel.decodeBudget n+ClosedFlagVector.readBudget n+4 := by
  have setup := BinaryPortLabel.decode_paid P s first second
  unfold removed
  dsimp only
  split
  · rename_i u _
    exact Nat.add_le_add_right (Nat.add_le_add setup (ClosedFlagVector.read_paid low u)) 4
  · omega

def run {n : ℕ} (D : Input n) (low : Flags n) : EncodedShortcutReachability.Input (3*n) × ℕ :=
  let P := BinaryPortLabel.prepare n
  let shape := ClosedBooleanMatrix.encode D.adjacency
  let flags := ClosedFlagVector.encode low
  let adjacency := matrix P.1 shape.1
  let inactive := runWithChildWork fun i => let r := removed P.1 flags.1 i; ((r.1,0),r.2)
  (⟨adjacency.1,inactive.1.1⟩,P.2+shape.2+flags.2+adjacency.2+inactive.2+4)

theorem run_value {n : ℕ} (D : Input n) (low : Flags n) :
    (run D low).1 =
      { adjacency := Vector.ofFn fun s => Vector.ofFn fun t => portAdj D (decodePort s) (decodePort t)
        removed := Vector.ofFn fun s => match decodePort s with
          | .inl v => low[v.val]
          | .inr _ => false } := by
  unfold run
  dsimp only
  congr 1
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [matrix,row,runWithChildWork_value,Vector.getElem_ofFn,cell,BinaryPortLabel.decode_value_eq,arc_value]
  · simp only [runWithChildWork_value,removed_value]

theorem portData_value {n : ℕ} (D : Input n) :
    (run D (EncodedPortPreparation.lowMask D)).1=EncodedPortPreparation.portData D :=
  run_value D (EncodedPortPreparation.lowMask D)

def budget {R : Type*} [Semiring R] (n : R) : R :=
  BinaryPortLabel.prepareBudget n+ClosedBooleanMatrix.encodeBudget n+ClosedFlagVector.encodeBudget n+
    matrixBudget n+childCeiling (3*n) 0 (BinaryPortLabel.decodeBudget n+ClosedFlagVector.readBudget n+4)+4

theorem run_paid {n : ℕ} (D : Input n) (low : Flags n) : (run D low).2 ≤ budget n := by
  let P := BinaryPortLabel.prepare n
  obtain ⟨first,second⟩ := BinaryPortLabel.prepare_fits n
  have adj := matrix_paid P.1 D first second
  let emit (s : Fin (3*n)) : (Bool × ℕ) × ℕ :=
    let flag := removed P.1 (ClosedFlagVector.encode low).1 s
    ((flag.1,0),flag.2)
  let cap := BinaryPortLabel.decodeBudget n+ClosedFlagVector.readBudget n+4
  have each (s : Fin (3*n)) : (emit s).2 ≤ cap := removed_paid P.1 low s first second
  have removedCost := (runWithChildWork_paid emit (fun _ => le_refl 0) each).trans (childBudget_le _ _ _)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (BinaryPortLabel.prepare_paid n)
      (ClosedBooleanMatrix.encode_paid D.adjacency)) (ClosedFlagVector.encode_paid low)) adj) removedCost) 4

theorem budget_mono {n m : ℕ} (hn : n ≤ m) : budget n ≤ budget m := by
  unfold budget matrixBudget cellBudget arcBudget BinaryPortLabel.prepareBudget BinaryPortLabel.decodeBudget
    ClosedBooleanMatrix.encodeBudget ClosedBooleanMatrix.readBudget ClosedFlagVector.encodeBudget
    ClosedFlagVector.readBudget childCeiling
  dsimp only
  gcongr

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,matrixBudget,cellBudget,arcBudget,BinaryPortLabel.prepareBudget,BinaryPortLabel.decodeBudget,
    ClosedBooleanMatrix.encodeBudget,ClosedBooleanMatrix.readBudget,ClosedFlagVector.encodeBudget,
    ClosedFlagVector.readBudget,childCeiling,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one,eval_zero]

end DirectedFlowCutGap.ClosedPortInputLayout
