import DirectedFlowCutGap.PaidMaskCount

/-! Count a residual row, column or label class with the same binary
increment code used for cut marginals. -/
namespace DirectedFlowCutGap.MeasuredResidualDegreeCount

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)

def tallyOn {n : ℕ} (read : Fin n → Bool × ℕ) : Bits × ℕ :=
  let visits := (List.finRange n).map read
  let tallied := PaidMaskCount.tally (visits.map Prod.fst)
  (tallied.1, tallied.2 + (visits.map Prod.snd).sum + (4*n+4))

def budget (n access : ℕ) : ℕ := PaidMaskCount.tallyBudget n + n*access + (4*n+4)

theorem tallyOn_spec {n : ℕ} (read : Fin n → Bool × ℕ) (access : ℕ)
    (bounds : ∀ i, (read i).2 ≤ access) :
    value (tallyOn read).1 = (Finset.univ.filter fun i => (read i).1 = true).card ∧
      (tallyOn read).1.length ≤ n ∧ (tallyOn read).2 ≤ budget n access := by
  let visits := (List.finRange n).map read
  let choices := visits.map Prod.fst
  have length : choices.length = n := by simp [choices, visits]
  have matching : choices.countP id = (Finset.univ.filter fun i => (read i).1 = true).card := by
    simp only [choices, visits, List.map_map, Function.comp_def, List.countP_map, id_eq]
    change (List.finRange n).countP (fun i => (read i).1) = _
    rw [List.countP_eq_length_filter]
    have nodup := (List.nodup_finRange n).filter (fun i => (read i).1)
    rw [← List.toFinset_card_of_nodup nodup]
    congr 1
    ext i
    simp
  obtain ⟨record, stored, tallyFee⟩ := PaidMaskCount.tally_spec choices
  rw [matching] at record
  rw [length] at stored tallyFee
  let fees := visits.map Prod.snd
  have each (fee : ℕ) (member : fee ∈ fees) : fee ≤ access := by
    obtain ⟨visit, occurs, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp occurs
    exact bounds i
  have feeBound := List.sum_le_length_nsmul fees access each
  have count : fees.length = n := by simp [fees, visits]
  rw [count, nsmul_eq_mul] at feeBound
  exact ⟨record, stored, Nat.add_le_add_right (Nat.add_le_add tallyFee feeBound) _⟩

def outDegree {n : ℕ} (residual : Adjacency n) (v : Fin n) : Bits × ℕ :=
  let row := EncodedArrayStorage.readCallback residual v
  let count := tallyOn (EncodedArrayStorage.readCallback row.1)
  (count.1, row.2 + count.2)

theorem outDegree_spec {n : ℕ} (residual : Adjacency n) (v : Fin n) :
    value (outDegree residual v).1 = (Finset.univ.filter fun u : Fin n => residual[v.val][u.val] = true).card ∧
      (outDegree residual v).1.length ≤ n ∧ (outDegree residual v).2 ≤ 7 + budget n 7 := by
  obtain ⟨equal, size, paid⟩ := tallyOn_spec (EncodedArrayStorage.readCallback residual[v.val]) 7 (fun _ => le_rfl)
  exact ⟨equal, size, Nat.add_le_add_left paid 7⟩

def inDegree {n : ℕ} (residual : Adjacency n) (v : Fin n) : Bits × ℕ :=
  tallyOn fun u : Fin n =>
    let row := EncodedArrayStorage.readCallback residual u
    let cell := EncodedArrayStorage.readCallback row.1 v
    (cell.1, row.2 + cell.2)

theorem inDegree_spec {n : ℕ} (residual : Adjacency n) (v : Fin n) :
    value (inDegree residual v).1 = (Finset.univ.filter fun u : Fin n => residual[u.val][v.val] = true).card ∧
      (inDegree residual v).1.length ≤ n ∧ (inDegree residual v).2 ≤ budget n 14 := by
  exact tallyOn_spec _ 14 (fun _ => le_rfl)

end DirectedFlowCutGap.MeasuredResidualDegreeCount
