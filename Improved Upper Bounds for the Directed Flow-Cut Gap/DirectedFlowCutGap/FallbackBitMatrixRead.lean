import DirectedFlowCutGap.BitIndexedRecords
import DirectedFlowCutGap.DirectNaturalView

/-! Read a stored matrix using the binary-addressed record walker for both
the row and the entry. The executable reader retains binary addresses. -/
namespace DirectedFlowCutGap.FallbackBitMatrixRead

open BinaryArithmetic (Bits value)

def pack {α : Type} {m n : Nat} (matrix : Vector (Vector α n) m) : List (List α) :=
  matrix.toList.map Vector.toList

def read {α : Type} (rows : List (List α)) (row column : Bits) : Option α × Nat :=
  let found := BitIndexedRecords.read rows row
  match found.1 with
  | none => (none,found.2+2)
  | some cells =>
    let entry := BitIndexedRecords.read cells column
    (entry.1,found.2+entry.2+3)

theorem read_value {α : Type} (rows : List (List α)) (row column : Bits) :
    (read rows row column).1 = rows[value row]?.bind (fun cells => cells[value column]?) := by
  simp only [read,BitIndexedRecords.read_value]
  cases choose : rows[value row]? <;> rfl

def budget (rows columns width : Nat) : Nat :=
  BitIndexedRecords.scanBound rows width+BitIndexedRecords.scanBound columns width+3

theorem read_paid {α : Type} {columns width : Nat} (rows : List (List α)) (row column : Bits)
    (rowFit : row.length ≤ width) (columnFit : column.length ≤ width)
    (entries : ∀ cells ∈ rows, cells.length ≤ columns) :
    (read rows row column).2 ≤ budget rows.length columns width := by
  have found := BitIndexedRecords.read_work rows row rowFit
  unfold read budget
  dsimp only
  split
  · omega
  · rename_i cells choose
    have present : rows[value row]? = some cells := (BitIndexedRecords.read_value rows row).symm.trans choose
    have loc := BitIndexedRecords.read_work cells column columnFit
    have extent : cells.length ≤ columns := entries cells (List.mem_of_getElem? present)
    have bound : BitIndexedRecords.scanBound cells.length width ≤ BitIndexedRecords.scanBound columns width :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right extent 1)
    exact Nat.add_le_add_right (Nat.add_le_add found (loc.trans bound)) _

private theorem packed_length {α : Type} {m n : Nat} (matrix : Vector (Vector α n) m) :
    (pack matrix).length = m := by simp [pack]

private theorem packed_row_length {α : Type} {m n : Nat} (matrix : Vector (Vector α n) m)
    (cells : List α) (member : cells ∈ pack matrix) : cells.length = n := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
  simp

def readFin {α : Type} {m n : Nat} (rows : List (List α)) (row : Fin m) (column : Fin n) : Option α × Nat :=
  let r := DirectNaturalView.encode row.val
  let c := DirectNaturalView.encode column.val
  let entry := read rows r.1 c.1
  (entry.1,r.2+c.2+entry.2+2)

theorem readFin_value {α : Type} {m n : Nat} (matrix : Vector (Vector α n) m) (row : Fin m) (column : Fin n) :
    (readFin (pack matrix) row column).1 = some matrix[row.val][column.val] := by
  simp only [readFin,read_value,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value,pack,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp)]
  simp only [Option.map_some,Option.bind_some,Vector.getElem_toList]
  rw [List.getElem?_eq_getElem (by simp),Vector.getElem_toList]

def finBudget (m n width : Nat) : Nat := 2*(16*(width+1)^2)+budget m n width+2

private theorem index_paid {n width : Nat} (i : Fin n) (fits : n.size ≤ width) :
    (DirectNaturalView.encode i.val).1.length ≤ width ∧
      (DirectNaturalView.encode i.val).2 ≤ 16*(width+1)^2 := by
  have size := (Nat.size_le_size i.isLt.le).trans fits
  rw [DirectNaturalView.encode_eq]
  refine ⟨?_,?_⟩
  · simpa only [BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using size
  · exact (BinaryNaturalView.encode_paid i.val).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) 2))

theorem readFin_paid {α : Type} {m n width : Nat} (matrix : Vector (Vector α n) m)
    (row : Fin m) (column : Fin n) (fitRows : m.size ≤ width) (fitColumns : n.size ≤ width) :
    (readFin (pack matrix) row column).2 ≤ finBudget m n width := by
  obtain ⟨rowFit,rowWork⟩ := index_paid row fitRows
  obtain ⟨colFit,colWork⟩ := index_paid column fitColumns
  have lookup := read_paid (pack matrix) (DirectNaturalView.encode row.val).1
    (DirectNaturalView.encode column.val).1 rowFit colFit
    (fun cells member => (packed_row_length matrix cells member).le)
  rw [packed_length matrix] at lookup
  unfold finBudget readFin
  dsimp only
  omega

theorem finBudget_mono {m n rows columns width wider : Nat}
    (rowOrder : m ≤ rows) (colOrder : n ≤ columns) (fit : width ≤ wider) :
    finBudget m n width ≤ finBudget rows columns wider := by
  unfold finBudget budget BitIndexedRecords.scanBound
  gcongr

end DirectedFlowCutGap.FallbackBitMatrixRead
