import DirectedFlowCutGap.MeasuredGroupedCutMask
import DirectedFlowCutGap.GroupedCutRows
import DirectedFlowCutGap.PaidMaskCount

/-! Retain the actual addressed cut masks and count their per-arc flags. -/
namespace DirectedFlowCutGap.MeasuredCutFrequency

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open MeasuredGroupedCutMask (mask mask_value mask_paid maskBudget)
open BinaryVectorAccess (readMatrix readMatrix_value readMatrix_paid)
open PaidMaskCount (tally tally_spec tallyBudget)

variable {n : Nat}

def prepare (cuts : List (GroupedCutRows n)) : List (Adjacency n) × Nat :=
  let masks := cuts.map fun row => mask row.arcs
  (masks.map Prod.fst,(masks.map Prod.snd).sum+4*cuts.length+4)

theorem prepare_spec (cuts : List (GroupedCutRows n)) :
    (prepare cuts).1 = cuts.map (fun row => DirectDemandWire.mask row.edges) ∧
      (prepare cuts).2 ≤ cuts.length*(maskBudget n+4)+4 := by
  constructor
  · simp only [prepare,List.map_map,Function.comp_def,mask_value,GroupedCutRows.edges_toFinset]
  · let fees := (cuts.map fun row => mask row.arcs).map Prod.snd
    have each (fee : Nat) (member : fee ∈ fees) : fee ≤ maskBudget n := by
      obtain ⟨pair,present,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp member
      obtain ⟨row,_,same⟩ := List.mem_map (f := fun row : GroupedCutRows n => mask row.arcs) |>.mp present
      rw [← same]
      exact mask_paid row.arcs row.length_le
    have total := List.sum_le_length_nsmul fees _ each
    have len : fees.length = cuts.length := by simp [fees]
    rw [len,nsmul_eq_mul] at total
    change fees.sum+4*cuts.length+4 ≤ _
    calc
      _ ≤ cuts.length*maskBudget n+4*cuts.length+4 := Nat.add_le_add_right (Nat.add_le_add_right total _) _
      _ = _ := by ring

def count (masks : List (Adjacency n)) (e : Fin n × Fin n) : Bits × Nat :=
  let reads := masks.map fun row => readMatrix row e.1 e.2
  let result := tally (reads.map Prod.fst)
  (result.1,result.2+(reads.map Prod.snd).sum+4*masks.length+4)

def countBudget (length width : Nat) : Nat :=
  tallyBudget length+length*(2*BinaryVectorAccess.budget width)+4*length+4

theorem count_spec (masks : List (Adjacency n)) (e : Fin n × Fin n) {width : Nat}
    (dimension : n.size ≤ width) :
    value (count masks e).1 = masks.countP (fun row => row[e.1.val][e.2.val]) ∧
      (count masks e).1.length ≤ masks.length ∧
      (count masks e).2 ≤ countBudget masks.length width := by
  let reads := masks.map fun row => readMatrix row e.1 e.2
  have flags : reads.map Prod.fst = masks.map (fun row => row[e.1.val][e.2.val]) := by
    simp [reads,List.map_map,Function.comp_def]
  have len : (reads.map Prod.fst).length = masks.length := by simp [reads]
  obtain ⟨val,stored,tallied⟩ := tally_spec (reads.map Prod.fst)
  rw [len] at stored tallied
  let fees := reads.map Prod.snd
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ 2*BinaryVectorAccess.budget width := by
    obtain ⟨pair,present,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp member
    obtain ⟨row,_,same⟩ := List.mem_map (f := fun row : Adjacency n => readMatrix row e.1 e.2) |>.mp present
    rw [← same]
    exact readMatrix_paid row e.1 e.2 dimension dimension
  have total := List.sum_le_length_nsmul fees _ each
  have size : fees.length = masks.length := by simp [fees,reads]
  rw [size,nsmul_eq_mul] at total
  refine ⟨?_,stored,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add tallied total) _) _⟩
  change value (tally (reads.map Prod.fst)).1 = _
  rw [val,flags,List.countP_map]
  rfl

theorem count_prepared (cuts : List (GroupedCutRows n)) (e : Fin n × Fin n) :
    value (count (prepare cuts).1 e).1 = cuts.countP (fun row => decide (e ∈ row.edges)) := by
  calc
    _ = (prepare cuts).1.countP (fun row => row[e.1.val][e.2.val]) :=
      (count_spec (prepare cuts).1 e (width := n.size) le_rfl).1
    _ = _ := by
      rw [(prepare_spec cuts).1,List.countP_map]
      simp [Function.comp_def,DirectDemandWire.mask]

end DirectedFlowCutGap.MeasuredCutFrequency
