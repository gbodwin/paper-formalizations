import DirectedFlowCutGap.BinaryVectorAccess
import DirectedFlowCutGap.BinaryFractionalWalkOracle
import DirectedFlowCutGap.RetainedTapeInput

/-! Read actual arcs and the stored zero-support flags before materializing
the candidate masks. -/
namespace DirectedFlowCutGap.MachineCheckedInventoryArcScan

open BinaryFractionalWalkOracle (Adjacency)

private abbrev Edge (n : ℕ) := Fin n × Fin n

private def select {n : ℕ} (A excluded : Adjacency n) (edge : Edge n) : Option (Edge n) × ℕ :=
  let present := BinaryVectorAccess.readMatrix A edge.1 edge.2
  if present.1 then
    let omitted := BinaryVectorAccess.readMatrix excluded edge.1 edge.2
    (if omitted.1 then none else some edge,present.2+omitted.2+2)
  else (none,present.2+2)

def scan {n : ℕ} (A excluded : Adjacency n) : List (Edge n) × ℕ :=
  let inspected := (RetainedTapeInput.allPairs n).map (select A excluded)
  (inspected.filterMap Prod.fst,(inspected.map Prod.snd).sum+inspected.length)

private theorem select_value {n : ℕ} (A excluded : Adjacency n) (avoid : Finset (Edge n)) (edge : Edge n)
    (saved : excluded[edge.1.val][edge.2.val] = decide (edge ∈ avoid)) :
    (select A excluded edge).1 = Option.guard
      (fun e => decide (e ∉ avoid) && A[e.1.val][e.2.val]) edge := by
  simp only [select,BinaryVectorAccess.readMatrix_value,saved,Option.guard]
  by_cases present : A[edge.1.val][edge.2.val] = true
  · by_cases removed : edge ∈ avoid <;> simp [present,removed]
  · simp [Bool.eq_false_of_not_eq_true present]

theorem scan_value {n : ℕ} (A excluded : Adjacency n) (avoid : Finset (Edge n))
    (saved : ∀ e : Edge n, excluded[e.1.val][e.2.val] = decide (e ∈ avoid)) :
    (scan A excluded).1 =
      ((RetainedTapeInput.allPairs n).filter fun e => A[e.1.val][e.2.val]).filter fun e => e ∉ avoid := by
  simp only [scan,List.filterMap_map,Function.comp_def,List.filter_filter,select_value A excluded avoid _ (saved _)]
  exact congrFun (List.filterMap_eq_filter (p := fun e : Edge n => decide (e ∉ avoid) && A[e.1.val][e.2.val])) _

theorem scan_nodup {n : ℕ} (A excluded : Adjacency n) : (scan A excluded).1.Nodup := by
  let avoid := Finset.univ.filter (fun e : Edge n => excluded[e.1.val][e.2.val])
  have saved (e : Edge n) : excluded[e.1.val][e.2.val] = decide (e ∈ avoid) := by
    simp [avoid]
  rw [scan_value A excluded avoid saved]
  exact ((RetainedTapeInput.allPairs_nodup n).filter _).filter _

theorem scan_length {n : ℕ} (A excluded : Adjacency n) : (scan A excluded).1.length ≤ n*n := by
  have count : (RetainedTapeInput.allPairs n).length = n*n := by simp [RetainedTapeInput.allPairs]
  exact (List.length_filterMap_le _ _).trans_eq ((List.length_map _).trans count)

private def selectBudget (n : ℕ) : ℕ := 4*BinaryVectorAccess.budget n.size+2

def budget (n : ℕ) : ℕ := n*n*(selectBudget n+1)

private theorem select_paid {n : ℕ} (A excluded : Adjacency n) (edge : Edge n) :
    (select A excluded edge).2 ≤ selectBudget n := by
  have present := BinaryVectorAccess.readMatrix_paid A edge.1 edge.2 (Nat.le_refl n.size) (Nat.le_refl n.size)
  have omitted := BinaryVectorAccess.readMatrix_paid excluded edge.1 edge.2 (Nat.le_refl n.size) (Nat.le_refl n.size)
  simp only [select,selectBudget]
  split <;> dsimp only <;> omega

theorem scan_paid {n : ℕ} (A excluded : Adjacency n) : (scan A excluded).2 ≤ budget n := by
  let inspected := (RetainedTapeInput.allPairs n).map (select A excluded)
  let fees := inspected.map Prod.snd
  have each (paid : ℕ) (member : paid ∈ fees) : paid ≤ selectBudget n := by
    obtain ⟨row,listed,rfl⟩ := List.mem_map.mp member
    obtain ⟨edge,_,rfl⟩ := List.mem_map.mp listed
    exact select_paid A excluded edge
  have summed := List.sum_le_length_nsmul _ _ each
  have count : inspected.length = n*n := by simp [inspected,RetainedTapeInput.allPairs]
  have feeCount : fees.length = n*n := (List.length_map _).trans count
  rw [feeCount,nsmul_eq_mul] at summed
  change fees.sum+inspected.length ≤ n*n*(selectBudget n+1)
  rw [count,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right summed _

end DirectedFlowCutGap.MachineCheckedInventoryArcScan
