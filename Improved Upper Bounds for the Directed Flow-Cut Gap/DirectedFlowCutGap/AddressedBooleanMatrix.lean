import DirectedFlowCutGap.EncodedArrayStorage
import DirectedFlowCutGap.BinaryFractionalWalkOracle

/-! Charged transpose, Boolean matrix product and entrywise intersection.
The costs use the retained array read and tabulation model. -/
namespace DirectedFlowCutGap.AddressedBooleanMatrix

open BinaryFractionalWalkOracle (Adjacency)

def transpose {n : ℕ} (input : Adjacency n) : Adjacency n × ℕ :=
  EncodedRoundingInput.tabulate fun t =>
    let row := EncodedRoundingInput.tabulate fun s =>
      let source := EncodedArrayStorage.readCallback input s
      let entry := EncodedArrayStorage.readCallback source.1 t
      (entry.1,source.2+entry.2+2)
    (row.1,row.2+2)

theorem transpose_cell {n : ℕ} (input : Adjacency n) (s t : Fin n) :
    (transpose input).1[s.val][t.val] = input[t.val][s.val] := by
  simp only [transpose,EncodedRoundingInput.tabulate_get,EncodedArrayStorage.readCallback]

private def scan {n : ℕ} (test : Fin n → Bool × ℕ) : (k : ℕ) → k ≤ n → Bool × ℕ
  | 0, _ => (false,1)
  | k+1, within =>
    let current := test ⟨k,within⟩
    if current.1 then (true,current.2+3) else
      let earlier := scan test k (Nat.le_of_succ_le within)
      (earlier.1,current.2+earlier.2+3)

private theorem scan_value {n : ℕ} (test : Fin n → Bool × ℕ) (k : ℕ) (within : k ≤ n) :
    (scan test k within).1 = true ↔ ∃ i : Fin n, i.val < k ∧ (test i).1 = true := by
  induction k with
  | zero => simp [scan]
  | succ k previous =>
    let last : Fin n := ⟨k,within⟩
    by_cases found : (test last).1 = true
    · change (if (test last).1 = true then (true,(test last).2+3) else _).1 = true ↔ _
      rw [ite_eq_left found]
      exact iff_of_true rfl ⟨last,Nat.lt_succ_self _,found⟩
    · change (if (test last).1 = true then (true,(test last).2+3) else _).1 = true ↔ _
      rw [ite_eq_right found]
      change (scan test k (Nat.le_of_succ_le within)).1 = true ↔ _
      rw [previous]
      constructor
      · rintro ⟨i,earlier,ready⟩
        exact ⟨i,earlier.trans (Nat.lt_succ_self _),ready⟩
      · rintro ⟨i,earlier,ready⟩
        have notLast : i.val ≠ k := by
          intro equal
          have same : i = last := Fin.ext equal
          exact found (same ▸ ready)
        exact ⟨i,by omega,ready⟩

private theorem scan_paid {n : ℕ} (test : Fin n → Bool × ℕ) (cost : ℕ)
    (fits : ∀ i, (test i).2 ≤ cost) (k : ℕ) (within : k ≤ n) :
    (scan test k within).2 ≤ k*(cost+3)+1 := by
  induction k with
  | zero => simp [scan]
  | succ k previous =>
    have nextPaid := fits ⟨k,within⟩
    have earlierPaid := previous (Nat.le_of_succ_le within)
    change (if (test ⟨k,within⟩).1 = true then (true,(test ⟨k,within⟩).2+3) else _).2 ≤ _
    rw [Nat.succ_mul]
    split <;> dsimp only <;> omega

private def productCell {n : ℕ} (left : Vector Bool n) (right : Adjacency n) (t : Fin n) : Bool × ℕ :=
  scan (fun k =>
    let x := EncodedArrayStorage.readCallback left k
    let y := EncodedArrayStorage.readCallback right k
    let z := EncodedArrayStorage.readCallback y.1 t
    (x.1 && z.1,x.2+y.2+z.2+3)) n le_rfl

def product {n : ℕ} (left right : Adjacency n) : Adjacency n × ℕ :=
  EncodedRoundingInput.tabulate fun s =>
    let leftRow := EncodedArrayStorage.readCallback left s
    let row := EncodedRoundingInput.tabulate fun t => productCell leftRow.1 right t
    (row.1,leftRow.2+row.2+2)

theorem product_cell {n : ℕ} (left right : Adjacency n) (s t : Fin n) :
    (product left right).1[s.val][t.val] = true ↔
      ∃ k : Fin n, left[s.val][k.val] = true ∧ right[k.val][t.val] = true := by
  simp only [product,productCell,EncodedRoundingInput.tabulate_get,EncodedArrayStorage.readCallback]
  rw [scan_value]
  simp only [Fin.isLt, true_and,Bool.and_eq_true]

def intersection {n : ℕ} (left right : Adjacency n) : Adjacency n × ℕ :=
  EncodedRoundingInput.tabulate fun s =>
    let a := EncodedArrayStorage.readCallback left s
    let b := EncodedArrayStorage.readCallback right s
    let row := EncodedRoundingInput.tabulate fun t =>
      let x := EncodedArrayStorage.readCallback a.1 t
      let y := EncodedArrayStorage.readCallback b.1 t
      (x.1 && y.1,x.2+y.2+3)
    (row.1,a.2+b.2+row.2+3)

theorem intersection_cell {n : ℕ} (left right : Adjacency n) (s t : Fin n) :
    (intersection left right).1[s.val][t.val] = true ↔
      left[s.val][t.val] = true ∧ right[s.val][t.val] = true := by
  simp only [intersection,EncodedRoundingInput.tabulate_get,EncodedArrayStorage.readCallback,Bool.and_eq_true]

private def matrixBudget (n rowCost entryCost : ℕ) : ℕ :=
  n * (rowCost + (n*entryCost + EncodedRoundingInput.arrayBound n)) +
    EncodedRoundingInput.arrayBound n

def transposeBudget (n : ℕ) : ℕ := matrixBudget n 2 16

theorem transpose_paid {n : ℕ} (input : Adjacency n) :
    (transpose input).2 ≤ transposeBudget n := by
  unfold transpose transposeBudget matrixBudget
  apply EncodedRoundingInput.tabulate_bound
  intro t
  have inner : (EncodedRoundingInput.tabulate fun s : Fin n =>
      let source := EncodedArrayStorage.readCallback input s
      let entry := EncodedArrayStorage.readCallback source.1 t
      (entry.1,source.2+entry.2+2)).2 ≤ n*16 + EncodedRoundingInput.arrayBound n := by
    apply EncodedRoundingInput.tabulate_bound
    intro s
    rfl
  change (EncodedRoundingInput.tabulate fun s : Fin n =>
    let source := EncodedArrayStorage.readCallback input s
    let entry := EncodedArrayStorage.readCallback source.1 t
    (entry.1,source.2+entry.2+2)).2+2 ≤ _
  omega

def productBudget (n : ℕ) : ℕ := matrixBudget n 9 (n*27+1)

private theorem productCell_paid {n : ℕ} (left : Vector Bool n) (right : Adjacency n) (t : Fin n) :
    (productCell left right t).2 ≤ n*27+1 := by
  unfold productCell
  exact scan_paid _ 24 (fun _ => le_rfl) n le_rfl

theorem product_paid {n : ℕ} (left right : Adjacency n) :
    (product left right).2 ≤ productBudget n := by
  unfold product productBudget matrixBudget
  apply EncodedRoundingInput.tabulate_bound
  intro s
  have inner := EncodedRoundingInput.tabulate_bound (productCell left[s.val] right) (n*27+1)
    (productCell_paid left[s.val] right)
  change 7+(EncodedRoundingInput.tabulate (productCell left[s.val] right)).2+2 ≤ _
  omega

def intersectionBudget (n : ℕ) : ℕ := matrixBudget n 17 17

theorem intersection_paid {n : ℕ} (left right : Adjacency n) :
    (intersection left right).2 ≤ intersectionBudget n := by
  unfold intersection intersectionBudget matrixBudget
  apply EncodedRoundingInput.tabulate_bound
  intro s
  have inner : (EncodedRoundingInput.tabulate fun t : Fin n =>
      let x := EncodedArrayStorage.readCallback left[s.val] t
      let y := EncodedArrayStorage.readCallback right[s.val] t
      (x.1 && y.1,x.2+y.2+3)).2 ≤ n*17 + EncodedRoundingInput.arrayBound n := by
    apply EncodedRoundingInput.tabulate_bound
    intro t
    rfl
  change 7+7+(EncodedRoundingInput.tabulate fun t : Fin n =>
      let x := EncodedArrayStorage.readCallback left[s.val] t
      let y := EncodedArrayStorage.readCallback right[s.val] t
      (x.1 && y.1,x.2+y.2+3)).2+3 ≤ _
  omega

end DirectedFlowCutGap.AddressedBooleanMatrix
