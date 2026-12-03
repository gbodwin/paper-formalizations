import DirectedFlowCutGap.MeasuredThresholdSignatures
import DirectedFlowCutGap.MeasuredCutFrequency
import Mathlib.Data.List.Nodup

/-! Count distinct cut supports by canonical addressed mask reads and
measured binary identifier comparison. -/
namespace DirectedFlowCutGap.MeasuredDistinctCutSupport

open BinaryFractionalWalkOracle (Adjacency)
open BinaryVectorAccess (readMatrix readMatrix_paid)
open MeasuredCutFrequency (prepare prepare_spec)
open MeasuredThresholdSignatures (unique unique_value unique_paid)

variable {n : Nat}

private def readKey (mask : Adjacency n) : List (Fin (n*n)) × Nat :=
  let cells := (List.finRange (n*n)).map fun i =>
    let (u,v) := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm i
    (i,readMatrix mask u v)
  ((cells.filter (fun cell => cell.2.1)).map Prod.fst,
    (cells.map fun cell => cell.2.2).sum+8*n*n+4)

def key (cut : Finset (Fin n × Fin n)) : List (Fin (n*n)) :=
  (List.finRange (n*n)).filter fun i => decide
    ((finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm i ∈ cut)

private theorem readKey_value (cut : Finset (Fin n × Fin n)) :
    (readKey (DirectDemandWire.mask cut)).1 = key cut := by
  simp [readKey,key,List.filter_map,List.map_map,Function.comp_def,DirectDemandWire.mask]
  rfl

theorem key_injective : Function.Injective (@key n) := by
  intro A B same
  ext e
  have member (cut : Finset (Fin n × Fin n)) : (finProdFinEquiv e) ∈ key cut ↔ e ∈ cut := by
    simp only [key,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,Equiv.symm_apply_apply]
  rw [← member A,← member B,same]

private def keyBudget (n width : Nat) : Nat :=
  n*n*(2*BinaryVectorAccess.budget width)+8*n*n+4

private theorem readKey_paid (mask : Adjacency n) {width : Nat} (dimension : n.size ≤ width) :
    (readKey mask).1.length ≤ n*n ∧ (readKey mask).2 ≤ keyBudget n width := by
  let cells := (List.finRange (n*n)).map fun i =>
    let (u,v) := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm i
    (i,readMatrix mask u v)
  have len : cells.length = n*n := by simp [cells]
  let fees := cells.map fun cell => cell.2.2
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ 2*BinaryVectorAccess.budget width := by
    obtain ⟨cell,listed,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
    exact readMatrix_paid mask (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 dimension dimension
  have total := List.sum_le_length_nsmul fees _ each
  have feeCount : fees.length = n*n := by simp [fees,len]
  rw [feeCount,nsmul_eq_mul] at total
  constructor
  · change ((cells.filter _).map Prod.fst).length ≤ _
    rw [List.length_map]
    exact (List.length_filter_le _ cells).trans_eq len
  · exact Nat.add_le_add_right (Nat.add_le_add_right total _) _

theorem eraseDups_nodup {A : Type*} [BEq A] [LawfulBEq A] (xs : List A) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,eraseDups_nodup _⟩
    simp [List.mem_eraseDups,List.mem_filter]
termination_by xs.length
decreasing_by exact (List.length_filter_le _ _).trans_lt (by simp)

private theorem erase_length {A : Type*} [BEq A] [LawfulBEq A] [DecidableEq A] (xs : List A) :
    xs.eraseDups.length = xs.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (eraseDups_nodup xs)]
  congr 1
  ext x
  simp [List.mem_eraseDups]

private theorem map_card {A B : Type} [DecidableEq A] [DecidableEq B]
    (xs : List A) (f : A → B) (inj : Function.Injective f) :
    (xs.map f).toFinset.card = xs.toFinset.card := by
  have same : (xs.map f).toFinset = xs.toFinset.image f := by ext; simp
  rw [same,Finset.card_image_of_injective _ inj]

def collect (cuts : List (GroupedCutRows n)) : List (List (Fin (n*n))) × Nat :=
  let masks := prepare cuts
  let keys := masks.1.map readKey
  (keys.map Prod.fst,masks.2+(keys.map Prod.snd).sum+4*cuts.length+4)

theorem collect_value (cuts : List (GroupedCutRows n)) :
    (collect cuts).1 = (cuts.map GroupedCutRows.edges).map key := by
  simp only [collect,(prepare_spec cuts).1]
  simp [List.map_map,Function.comp_def,readKey_value]

theorem key_nodup (cut : Finset (Fin n × Fin n)) : (key cut).Nodup :=
  (List.nodup_finRange _).filter _

def collectBudget (n count width : Nat) : Nat :=
  count*(MeasuredGroupedCutMask.maskBudget n+4)+4+count*keyBudget n width+4*count+4

theorem collect_paid (cuts : List (GroupedCutRows n)) {width : Nat} (dimension : n.size ≤ width) :
    (collect cuts).2 ≤ collectBudget n cuts.length width := by
  let keys := (prepare cuts).1.map readKey
  let fees := keys.map Prod.snd
  have feeCount : fees.length = cuts.length := by simp [fees,keys,(prepare_spec cuts).1]
  have parts (fee : Nat) (hit : fee ∈ fees) : fee ≤ keyBudget n width := by
    obtain ⟨r,rIn,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp hit
    obtain ⟨mask,_,same⟩ := List.mem_map (f := readKey) |>.mp rIn
    rw [← same]
    exact (readKey_paid mask dimension).2
  have feesPaid := List.sum_le_length_nsmul fees _ parts
  rw [feeCount,nsmul_eq_mul] at feesPaid
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (prepare_spec cuts).2 feesPaid) _) _

def run (cuts : List (GroupedCutRows n)) : Nat × Nat :=
  let masks := prepare cuts
  let keys := masks.1.map readKey
  let result := unique (keys.map Prod.fst)
  (result.1.length,masks.2+(keys.map Prod.snd).sum+result.2+8*cuts.length+4)

theorem run_value (cuts : List (GroupedCutRows n)) :
    (run cuts).1 = (cuts.map GroupedCutRows.edges).dedup.length := by
  have shape : ((prepare cuts).1.map readKey).map Prod.fst =
      (cuts.map GroupedCutRows.edges).map key := by
    rw [(prepare_spec cuts).1]
    simp [List.map_map,Function.comp_def,readKey_value]
  simp only [run,unique_value,shape]
  rw [erase_length,map_card _ _ key_injective]
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup (cuts.map GroupedCutRows.edges)),List.toFinset_dedup]

def budget (n count width : Nat) : Nat :=
  count*(MeasuredGroupedCutMask.maskBudget n+4)+4+count*keyBudget n width+
    MeasuredThresholdSignatures.budget (n*n) count (n*n)+8*count+4

theorem run_paid (cuts : List (GroupedCutRows n)) {width : Nat} (dimension : n.size ≤ width) :
    (run cuts).2 ≤ budget n cuts.length width := by
  let keys := (prepare cuts).1.map readKey
  have len : keys.length = cuts.length := by
    simp [keys,(prepare_spec cuts).1]
  have each (r : List (Fin (n*n)) × Nat) (hit : r ∈ keys) :
      r.1.length ≤ n*n ∧ r.2 ≤ keyBudget n width := by
    obtain ⟨mask,_,rfl⟩ := List.mem_map.mp hit
    exact readKey_paid mask dimension
  have rows (row : List (Fin (n*n))) (hit : row ∈ keys.map Prod.fst) : row.length ≤ n*n := by
    obtain ⟨r,rIn,rfl⟩ := List.mem_map.mp hit
    exact (each r rIn).1
  let fees := keys.map Prod.snd
  have feeCount : fees.length = cuts.length := by simp [fees,len]
  have parts (fee : Nat) (hit : fee ∈ fees) : fee ≤ keyBudget n width := by
    obtain ⟨r,rIn,rfl⟩ := List.mem_map.mp hit
    exact (each r rIn).2
  have feesPaid := List.sum_le_length_nsmul fees _ parts
  rw [feeCount,nsmul_eq_mul] at feesPaid
  have uniquePaid := unique_paid (keys.map Prod.fst) rows
  rw [List.length_map,len] at uniquePaid
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (prepare_spec cuts).2 feesPaid) uniquePaid) _) _

end DirectedFlowCutGap.MeasuredDistinctCutSupport
