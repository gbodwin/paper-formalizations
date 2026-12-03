import DirectedFlowCutGap.MeasuredGridIndexSplit
import DirectedFlowCutGap.MeasuredDistinctCutSupport

/-! Read and reconstruct cut signatures with measured row-major division
rather than using the typed coordinate projection at execution time. -/
namespace DirectedFlowCutGap.MeasuredCanonicalCompactionIO

open BinaryFractionalWalkOracle (Adjacency)
open BinaryVectorAccess (readMatrix readMatrix_paid)
open MeasuredGridIndexSplit (split split_value split_paid)
open MeasuredDistinctCutSupport (key)

variable {n : Nat}

def readKey (mask : Adjacency n) : List (Fin (n*n)) × Nat :=
  let cells := (List.finRange (n*n)).map fun i =>
    let coordinate := split i
    let bit := readMatrix mask coordinate.1.1 coordinate.1.2
    (i,bit.1,coordinate.2+bit.2)
  ((cells.filter (fun cell => cell.2.1)).map Prod.fst,
    (cells.map fun cell => cell.2.2).sum+8*n*n+4)

theorem readKey_value (cut : Finset (Fin n × Fin n)) :
    (readKey (DirectDemandWire.mask cut)).1 = key cut := by
  simp [readKey,key,List.filter_map,List.map_map,Function.comp_def,DirectDemandWire.mask,split_value]
  rfl

def readBudget (n width : Nat) : Nat :=
  n*n*(MeasuredGridIndexSplit.budget width+2*BinaryVectorAccess.budget width)+8*n*n+4

theorem readKey_paid (mask : Adjacency n) {width : Nat} (dimension : n.size ≤ width) :
    (readKey mask).2 ≤ readBudget n width := by
  let cells := (List.finRange (n*n)).map fun i =>
    let coordinate := split i
    let bit := readMatrix mask coordinate.1.1 coordinate.1.2
    (i,bit.1,coordinate.2+bit.2)
  let fees := cells.map fun cell => cell.2.2
  have each (fee : Nat) (present : fee ∈ fees) :
      fee ≤ MeasuredGridIndexSplit.budget width+2*BinaryVectorAccess.budget width := by
    obtain ⟨cell,kept,rfl⟩ := List.mem_map.mp present
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp kept
    exact Nat.add_le_add (split_paid i dimension)
      (readMatrix_paid mask (split i).1.1 (split i).1.2 dimension dimension)
  have len : fees.length = n*n := by simp [fees,cells]
  have through := List.sum_le_length_nsmul fees _ each
  rw [len,nsmul_eq_mul] at through
  exact Nat.add_le_add_right (Nat.add_le_add_right through _) _

def reconstruct (ids : List (Fin (n*n))) (distinct : ids.Nodup) : GroupedCutRows n × Nat :=
  let reached := ids.map split
  let arcs := reached.map Prod.fst
  let unique : arcs.Nodup := by
    change ((ids.map split).map Prod.fst).Nodup
    simpa only [List.map_map,Function.comp_def,split_value] using distinct.map finProdFinEquiv.symm.injective
  (⟨arcs,unique⟩,(reached.map Prod.snd).sum+4*ids.length+4)

theorem reconstruct_value (ids : List (Fin (n*n))) (distinct : ids.Nodup) :
    (reconstruct ids distinct).1.arcs = ids.map finProdFinEquiv.symm := by
  simp only [reconstruct,List.map_map,Function.comp_def,split_value]

theorem reconstruct_paid (ids : List (Fin (n*n))) (distinct : ids.Nodup) {width : Nat}
    (dimension : n.size ≤ width) :
    (reconstruct ids distinct).2 ≤ ids.length*(MeasuredGridIndexSplit.budget width+4)+4 := by
  let fees := (ids.map split).map Prod.snd
  have each (fee : Nat) (present : fee ∈ fees) : fee ≤ MeasuredGridIndexSplit.budget width := by
    obtain ⟨out,kept,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp present
    obtain ⟨i,_,same⟩ := List.mem_map (f := split) |>.mp kept
    rw [← same]
    exact split_paid i dimension
  have len : fees.length = ids.length := by simp [fees]
  have summed := List.sum_le_length_nsmul fees _ each
  rw [len,nsmul_eq_mul] at summed
  change fees.sum+4*ids.length+4 ≤ _
  calc
    _ ≤ ids.length*MeasuredGridIndexSplit.budget width+4*ids.length+4 :=
      Nat.add_le_add_right (Nat.add_le_add_right summed _) _
    _ = _ := by ring

def collect (cuts : List (GroupedCutRows n)) : List (List (Fin (n*n))) × Nat :=
  let prepared := MeasuredCutFrequency.prepare cuts
  let keys := prepared.1.map readKey
  (keys.map Prod.fst,prepared.2+(keys.map Prod.snd).sum+4*cuts.length+4)

theorem collect_value (cuts : List (GroupedCutRows n)) :
    (collect cuts).1 = (MeasuredDistinctCutSupport.collect cuts).1 := by
  simp only [collect,(MeasuredCutFrequency.prepare_spec cuts).1,MeasuredDistinctCutSupport.collect_value]
  simp [List.map_map,Function.comp_def,readKey_value]

def collectBudget (n count width : Nat) : Nat :=
  count*(MeasuredGroupedCutMask.maskBudget n+4)+4+count*readBudget n width+4*count+4

theorem collect_paid (cuts : List (GroupedCutRows n)) {width : Nat} (dimension : n.size ≤ width) :
    (collect cuts).2 ≤ collectBudget n cuts.length width := by
  let keys := (MeasuredCutFrequency.prepare cuts).1.map readKey
  let fees := keys.map Prod.snd
  have len : fees.length = cuts.length := by simp [fees,keys,(MeasuredCutFrequency.prepare_spec cuts).1]
  have each (fee : Nat) (present : fee ∈ fees) : fee ≤ readBudget n width := by
    obtain ⟨entry,found,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp present
    obtain ⟨mask,_,same⟩ := List.mem_map (f := readKey) |>.mp found
    rw [← same]
    exact readKey_paid mask dimension
  have feesPaid := List.sum_le_length_nsmul fees _ each
  rw [len,nsmul_eq_mul] at feesPaid
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (MeasuredCutFrequency.prepare_spec cuts).2 feesPaid) _) _

def distinct (cuts : List (GroupedCutRows n)) : Nat × Nat :=
  let keys := collect cuts
  let result := MeasuredThresholdSignatures.unique keys.1
  (result.1.length,keys.2+result.2+4*cuts.length+4)

theorem distinct_value (cuts : List (GroupedCutRows n)) :
    (distinct cuts).1 = (MeasuredDistinctCutSupport.run cuts).1 := by
  change (MeasuredThresholdSignatures.unique (collect cuts).1).1.length =
    (MeasuredThresholdSignatures.unique (MeasuredDistinctCutSupport.collect cuts).1).1.length
  rw [collect_value,MeasuredDistinctCutSupport.collect_value]

def distinctBudget (n count width : Nat) : Nat :=
  collectBudget n count width+MeasuredThresholdSignatures.budget (n*n) count (n*n)+4*count+4

theorem distinct_paid (cuts : List (GroupedCutRows n)) {width : Nat} (dimension : n.size ≤ width) :
    (distinct cuts).2 ≤ distinctBudget n cuts.length width := by
  have cap (ids : List (Fin (n*n))) (present : ids ∈ (collect cuts).1) : ids.length ≤ n*n := by
    rw [collect_value,MeasuredDistinctCutSupport.collect_value] at present
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp present
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have uniquePaid := MeasuredThresholdSignatures.unique_paid (collect cuts).1 cap
  have count : (collect cuts).1.length = cuts.length := by
    rw [collect_value,MeasuredDistinctCutSupport.collect_value,List.length_map,List.length_map]
  rw [count] at uniquePaid
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (collect_paid cuts dimension) uniquePaid) _) _

end DirectedFlowCutGap.MeasuredCanonicalCompactionIO
