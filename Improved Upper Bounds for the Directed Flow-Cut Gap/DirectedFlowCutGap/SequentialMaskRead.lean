import DirectedFlowCutGap.SequentialResultScan

/-! A bit-addressed read of a mask stored as a sequence of rows. The
dimension is untrusted. No host index or decoded dimension controls a
loop. The outer scan treats a row as a reference to its bit list. -/
namespace DirectedFlowCutGap.SequentialMaskRead
open BinaryArithmetic (Bits value)
open BitIndexedRecords (read read_value read_work scanBound)
open SequentialResultScan (scan budget step)
variable {A : Type}

def exactRead (cells : List A) (dim : Bits) : Option (List A) × ℕ :=
  let extra := read cells dim
  match extra.1 with
  | some _ => (none,extra.2+4)
  | none =>
    let result := scan cells dim
    (result.1,extra.2+result.2+4)

def bound {R : Type*} [Semiring R] (size width : R) : R :=
  (size+1)*(12*(width+1)+4) + budget size width + 4

theorem exact_spec (cells : List A) (dim : Bits) {size width : ℕ}
    (stored : cells.length ≤ size) (fits : dim.length ≤ width) :
    (exactRead cells dim).1 = (if cells.length = value dim then some cells else none) ∧
    (exactRead cells dim).2 ≤ bound size width := by
  have lookup := read_work cells dim fits
  have raised : scanBound cells.length width ≤ scanBound size width := by
    unfold scanBound
    gcongr
  have readFee := lookup.trans raised
  have limit : bound size width = scanBound size width + budget size width + 4 := rfl
  rw [limit,exactRead]
  by_cases h : value dim < cells.length
  · have extra : (read cells dim).1 = some cells[value dim] := by
      rw [read_value,List.getElem?_eq_getElem h]
    simp only [extra,ite_eq_right (Nat.ne_of_gt h),true_and]
    omega
  · have endAt : cells.length ≤ value dim := by omega
    have extra : (read cells dim).1 = none := by rw [read_value,List.getElem?_eq_none endAt]
    obtain ⟨out,fee⟩ := SequentialResultScan.spec cells dim fits
    have growth : budget cells.length width ≤ budget size width := by
      unfold budget step
      gcongr
    simp only [extra,out]
    refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add readFee (fee.trans growth)) 4⟩
    by_cases eq : cells.length = value dim
    · rw [ite_eq_left eq.ge,ite_eq_left eq,List.take_of_length_le endAt]
    · rw [ite_eq_right (by omega : ¬ value dim ≤ cells.length),ite_eq_right eq]

def rows (dim : Bits) : List Bits → Option (List Bits) × ℕ
  | [] => (some [],2)
  | row::tail =>
    let cell := exactRead row dim
    match cell.1 with
    | none => (none,cell.2+4)
    | some x =>
      let rest := rows dim tail
      (rest.1.map (x :: ·),cell.2+rest.2+6)

def Square (data : List Bits) (n : ℕ) : Prop :=
  data.length = n ∧ ∀ row ∈ data, row.length = n

def grid (data : List Bits) (dim : Bits) : Option (List Bits) × ℕ :=
  let outer := exactRead data dim
  match outer.1 with
  | none => (none,outer.2+4)
  | some table =>
    let result := rows dim table
    (result.1,outer.2+result.2+4)

private theorem row_spec (data : List Bits) (dim : Bits) {size width : ℕ}
    (stored : ∀ x ∈ data, x.length ≤ size) (fits : dim.length ≤ width) :
    ((rows dim data).1 = some data ↔ ∀ x ∈ data, x.length = value dim) ∧
    ((rows dim data).1 = none ↔ ¬ ∀ x ∈ data, x.length = value dim) ∧
    (rows dim data).2 ≤ data.length * (bound size width + 6) + 2 := by
  induction data with
  | nil => simp [rows]
  | cons head tail ih =>
    obtain ⟨present,missing,fee⟩ := ih (fun x mem => stored x (List.mem_cons_of_mem _ mem))
    obtain ⟨out,cost⟩ := exact_spec head dim (stored head List.mem_cons_self) fits
    rw [rows,List.length_cons,Nat.succ_mul]
    by_cases eq : head.length = value dim
    · rw [ite_eq_left eq] at out
      simp only [out,List.forall_mem_cons,eq,true_and]
      by_cases rest : ∀ x ∈ tail, x.length = value dim
      · rw [present.mpr rest,Option.map_some]
        exact ⟨⟨fun _ => rest,fun _ => rfl⟩,
          ⟨fun h => by contradiction,fun h => False.elim (h rest)⟩,by omega⟩
      · simp only [missing.mpr rest,Option.map_none,rest,reduceCtorEq,not_false_eq_true,
          iff_self,true_and]
        omega
    · rw [ite_eq_right eq] at out
      simp only [out,List.forall_mem_cons,eq,false_and,not_false_eq_true,reduceCtorEq,
        iff_self,true_and]
      omega

def gridBound {R : Type*} [Semiring R] (size width : R) : R :=
  bound size width + (size*(bound size width+6)+2)+4

theorem grid_spec (data : List Bits) (dim : Bits) {size width : ℕ}
    (height : data.length ≤ size) (stored : ∀ x ∈ data, x.length ≤ size)
    (fits : dim.length ≤ width) :
    ((grid data dim).1 = some data ↔ Square data (value dim)) ∧
    ((grid data dim).1 = none ↔ ¬ Square data (value dim)) ∧
    (grid data dim).2 ≤ gridBound size width := by
  obtain ⟨out,cost⟩ := exact_spec data dim height fits
  obtain ⟨yes,no,fee⟩ := row_spec data dim stored fits
  rw [grid,gridBound]
  by_cases eq : data.length = value dim
  · rw [ite_eq_left eq] at out
    simp only [out,Square,eq,true_and]
    exact ⟨yes,no,Nat.add_le_add_right (Nat.add_le_add cost (fee.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ height) 2))) 4⟩
  · rw [ite_eq_right eq] at out
    simp only [out,Square,eq,false_and,not_false_eq_true,reduceCtorEq,iff_self,true_and]
    omega

end DirectedFlowCutGap.SequentialMaskRead
