import DirectedFlowCutGap.EncodedSequenceAccess
import DirectedFlowCutGap.DirectNaturalView
import DirectedFlowCutGap.RetainedGridState

/-! Closed pair-spine storage and binary access for an adjacency matrix.
The read path selects a recorded row and Boolean through the two fixed
sequence bodies. -/
namespace DirectedFlowCutGap.ClosedBooleanMatrix

open BinaryArithmetic Polynomial
open EncodedSequenceAccess (Value read2 read2_get read2_bound read2Bound)
open RetainedGridState (PairFlags)

private def packRow : List Bool → Value × ℕ
  | [] => (.empty,4)
  | bit::tail =>
    let rest := packRow tail
    (.pair (.flag bit) rest.1,rest.2+8)

private theorem row_spec (row : List Bool) :
    (packRow row).1=EncodedSequenceAccess.sequence (row.map Value.flag) ∧ (packRow row).2=8*row.length+4 := by
  induction row with
  | nil => exact ⟨rfl,rfl⟩
  | cons bit tail ih =>
    refine ⟨?_,?_⟩
    · simp only [packRow,List.map_cons,EncodedSequenceAccess.sequence,ih.1]
    · simp only [packRow,ih.2,List.length_cons]
      omega

private def pack : List (List Bool) → Value × ℕ
  | [] => (.empty,4)
  | row::tail =>
    let first := packRow row
    let rest := pack tail
    (.pair first.1 rest.1,first.2+rest.2+8)

private theorem pack_spec (rows : List (List Bool)) {columns : ℕ}
    (fits : ∀ row ∈ rows, row.length ≤ columns) :
    (pack rows).1=EncodedSequenceAccess.sequence ((rows.map (List.map Value.flag)).map EncodedSequenceAccess.sequence) ∧
      (pack rows).2 ≤ rows.length*(8*columns+12)+4 := by
  induction rows with
  | nil => exact ⟨rfl,by simp only [pack,List.length_nil,zero_mul,zero_add,le_refl]⟩
  | cons first tail ih =>
    obtain ⟨value,work⟩ := ih (fun row member => fits row (List.mem_cons_of_mem _ member))
    have width := fits first List.mem_cons_self
    obtain ⟨row,fee⟩ := row_spec first
    refine ⟨?_,?_⟩
    · rw [pack,List.map_cons,List.map_cons,EncodedSequenceAccess.sequence,row,value]
    · change (packRow first).2+(pack tail).2+8 ≤ (tail.length+1)*(8*columns+12)+4
      rw [fee,Nat.add_mul,Nat.one_mul]
      omega

/-- Encode the closed pair-spine representation from the typed boundary. -/
def encode {n : ℕ} (matrix : PairFlags n) : Value × ℕ :=
  pack (matrix.toList.map Vector.toList)

def encodeBudget {R : Type*} [Semiring R] (n : R) : R := n*(8*n+12)+4

private theorem packed_spec {n : ℕ} (matrix : PairFlags n) :
    (encode matrix).1=EncodedSequenceAccess.sequence ((matrix.toList.map (fun row => row.toList.map Value.flag)).map EncodedSequenceAccess.sequence) ∧
      (encode matrix).2 ≤ encodeBudget n := by
  have width : ∀ row ∈ matrix.toList.map Vector.toList, row.length ≤ n := by
    intro row member
    obtain ⟨value,_,rfl⟩ := List.mem_map.mp member
    simp only [Vector.length_toList,le_refl]
  have spec := pack_spec (matrix.toList.map Vector.toList) width
  simpa only [encode,List.length_map,Vector.length_toList,List.map_map,Function.comp_def,encodeBudget] using spec

private def foundFlag : Option Value → Bool
  | some (.flag b) => b
  | _ => false

def read {n : ℕ} (matrix : Value) (i j : Fin n) : Bool × ℕ :=
  let row := DirectNaturalView.encode i.val
  let col := DirectNaturalView.encode j.val
  let found := read2 row.1 col.1 matrix
  (foundFlag found.1,row.2+col.2+found.2+8)

theorem read_value {n : ℕ} (matrix : PairFlags n) (i j : Fin n) :
    (read (encode matrix).1 i j).1=matrix[i.val][j.val] := by
  let row := DirectNaturalView.encode i.val
  let col := DirectNaturalView.encode j.val
  have atRow : value row.1=i.val := by simp only [row,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have atCol : value col.1=j.val := by simp only [col,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have hi : i.val < matrix.toList.length := by simpa only [Vector.length_toList] using i.isLt
  have hj : j.val < (matrix[i.val] : Vector Bool n).toList.length := by simpa only [Vector.length_toList] using j.isLt
  change foundFlag (read2 row.1 col.1 (encode matrix).1).1 = _
  rw [(packed_spec matrix).1,read2_get,atRow,atCol,List.getElem?_map,
    List.getElem?_eq_getElem hi,Option.map_some,Option.bind_some]
  simp only [Vector.getElem_toList,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,foundFlag]

def readBudget {R : Type*} [Semiring R] (n : R) : R :=
  32*(n+1)^2+40*(n+1)^2+4*(3*n+1)+24

theorem read_paid {n : ℕ} (matrix : PairFlags n) (i j : Fin n) :
    (read (encode matrix).1 i j).2 ≤ readBudget n := by
  let row := DirectNaturalView.encode i.val
  let col := DirectNaturalView.encode j.val
  have index (v : Fin n) : (DirectNaturalView.encode v.val).1.length ≤ n := by
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans v.isLt.le
  have fee (v : Fin n) : (DirectNaturalView.encode v.val).2 ≤ 16*(n+1)^2 := by
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid v.val).trans (by
      have size := (Nat.size_le.mpr Nat.lt_two_pow_self : v.val.size≤v.val).trans v.isLt.le
      gcongr)
  let rows := matrix.toList.map fun r => r.toList.map Value.flag
  have length : rows.length=n := by simp only [rows,List.length_map,Vector.length_toList]
  have fits : ∀ values ∈ rows, values.length ≤ n := by
    intro values found
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
    simp only [List.length_map,Vector.length_toList,le_refl]
  have size : ∀ values ∈ rows, ∀ x ∈ values, x.size ≤ 2 := by
    intro values found x member
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp found
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp member
    exact le_rfl
  have checked := read2_bound row.1 col.1 rows n n 2 (index i) (index j) fits size
  rw [length] at checked
  have same : (encode matrix).1=EncodedSequenceAccess.sequence (rows.map EncodedSequenceAccess.sequence) := (packed_spec matrix).1
  change row.2+col.2+(read2 row.1 col.1 (encode matrix).1).2+8 ≤ readBudget n
  rw [same]
  have rowFee : row.2 ≤ 16*(n+1)^2 := fee i
  have colFee : col.2 ≤ 16*(n+1)^2 := fee j
  unfold readBudget read2Bound at *
  simp only [pow_two,Nat.mul_assoc] at *
  omega

theorem encode_paid {n : ℕ} (matrix : PairFlags n) : (encode matrix).2 ≤ encodeBudget n := (packed_spec matrix).2

theorem encodeBudget_eval (n : Polynomial ℕ) (x : ℕ) : (encodeBudget n).eval x=encodeBudget (n.eval x) := by
  simp only [encodeBudget,eval_mul,eval_add,eval_ofNat]

theorem readBudget_eval (n : Polynomial ℕ) (x : ℕ) : (readBudget n).eval x=readBudget (n.eval x) := by
  simp only [readBudget,eval_mul,eval_add,eval_pow,eval_ofNat,eval_one]

end DirectedFlowCutGap.ClosedBooleanMatrix
