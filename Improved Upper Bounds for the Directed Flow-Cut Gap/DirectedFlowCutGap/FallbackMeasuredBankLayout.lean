import DirectedFlowCutGap.FallbackBitMatrixRead

/-! Record the row-by-row construction of the matrix record banks.
Payloads are retained at the records. This charge covers the record
layout, with the array control and machine representation separate. -/
namespace DirectedFlowCutGap.FallbackMeasuredBankLayout

private def pushCell {α : Type} (cell : α) (next : List α × Nat) : List α × Nat :=
  (cell :: next.1,next.2+4)

def row {α : Type} {n : Nat} (cells : Vector α n) : List α × Nat :=
  cells.foldr pushCell ([],1)

private theorem cell_fold {α : Type} (cells : List α) :
    cells.foldr pushCell ([],1) = (cells,4*cells.length+1) := by
  induction cells with
  | nil => rfl
  | cons cell rest ih =>
    rw [List.foldr_cons,ih]
    simp only [pushCell,List.length_cons,Prod.mk.injEq,true_and]
    omega

theorem row_spec {α : Type} {n : Nat} (cells : Vector α n) :
    row cells = (cells.toList,4*n+1) := by
  rw [row,← Vector.foldr_toList,cell_fold,Vector.length_toList]

private def pushRow {α : Type} {n : Nat} (cells : Vector α n)
    (next : List (List α) × Nat) : List (List α) × Nat :=
  let stored := row cells
  (stored.1 :: next.1,stored.2+next.2+5)

def budget (rows columns : Nat) : Nat := rows*(4*columns+6)+1

def pack {α : Type} {m n : Nat} (matrix : Vector (Vector α n) m) : List (List α) × Nat :=
  matrix.foldr pushRow ([],1)

private theorem row_fold {α : Type} {n : Nat} (rows : List (Vector α n)) :
    rows.foldr pushRow ([],1) = (rows.map Vector.toList,budget rows.length n) := by
  induction rows with
  | nil => simp [budget]
  | cons current rest ih =>
    rw [List.foldr_cons,ih]
    simp only [pushRow,row_spec,List.map_cons,List.length_cons,Prod.mk.injEq,true_and,budget,Nat.add_mul,Nat.one_mul]
    omega

theorem pack_spec {α : Type} {m n : Nat} (matrix : Vector (Vector α n) m) :
    pack matrix = (FallbackBitMatrixRead.pack matrix,budget m n) := by
  rw [pack,← Vector.foldr_toList,row_fold,Vector.length_toList]
  rfl

theorem budget_mono {m n rows columns : Nat} (rowOrder : m ≤ rows) (columnOrder : n ≤ columns) :
    budget m n ≤ budget rows columns := by
  unfold budget
  gcongr

end DirectedFlowCutGap.FallbackMeasuredBankLayout
