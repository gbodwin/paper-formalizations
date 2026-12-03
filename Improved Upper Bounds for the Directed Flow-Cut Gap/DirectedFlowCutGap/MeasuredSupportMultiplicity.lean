import DirectedFlowCutGap.MeasuredThresholdSignatures
import DirectedFlowCutGap.PaidMaskCount

/-! Count actual occurrences of a retained cut signature without a native
natural-valued equality tally. -/
namespace DirectedFlowCutGap.MeasuredSupportMultiplicity

open BinaryNaturalView (decode decode_value decode_paid)
open MeasuredThresholdSignatures (unique unique_value unique_paid)
open PaidMaskCount (tally tally_spec tallyBudget)

variable {n : Nat}

private def sameSignature (key row : List (Fin n)) : Bool × Nat :=
  let selected := unique [key,row]
  (selected.1.length == 1,selected.2+8)

private theorem matches_value (key row : List (Fin n)) :
    (sameSignature key row).1 = (row == key) := by
  simp only [sameSignature,unique_value,List.eraseDups_cons,List.filter_cons,List.filter_nil]
  cases row == key <;> simp [List.eraseDups_cons]

private def matchBudget (n width : Nat) : Nat := MeasuredThresholdSignatures.budget n 2 width+8

private theorem matches_paid (key row : List (Fin n)) {width : Nat}
    (keyWidth : key.length ≤ width) (rowWidth : row.length ≤ width) :
    (sameSignature key row).2 ≤ matchBudget n width := by
  have bound := unique_paid [key,row] (width := width) (fun xs hit => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl <;> assumption)
  exact Nat.add_le_add_right bound 8

def run (key : List (Fin n)) (rows : List (List (Fin n))) : Nat × Nat :=
  let tested := rows.map (sameSignature key)
  let grouped := tally (tested.map Prod.fst)
  let amount := decode grouped.1
  (amount.1,(tested.map Prod.snd).sum+grouped.2+amount.2+8*rows.length+4)

theorem run_value (key : List (Fin n)) (rows : List (List (Fin n))) :
    (run key rows).1 = rows.count key := by
  simp only [run,decode_value,(tally_spec _).1,List.map_map,Function.comp_def,matches_value,
    List.countP_map,id_eq]
  rfl

def budget (n rows width : Nat) : Nat :=
  rows*matchBudget n width+tallyBudget rows+16*(rows+1)^2+8*rows+4

theorem run_paid (key : List (Fin n)) (rows : List (List (Fin n))) {width : Nat}
    (keyWidth : key.length ≤ width) (rowsWidth : ∀ row ∈ rows, row.length ≤ width) :
    (run key rows).2 ≤ budget n rows.length width := by
  let tested := rows.map (sameSignature key)
  let fees := tested.map Prod.snd
  have feesLength : fees.length = rows.length := by simp [fees,tested]
  have each (fee : Nat) (hit : fee ∈ fees) : fee ≤ matchBudget n width := by
    obtain ⟨out,present,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp hit
    obtain ⟨row,member,same⟩ := List.mem_map (f := sameSignature key) |>.mp present
    rw [← same]
    exact matches_paid key row keyWidth (rowsWidth row member)
  have paid := List.sum_le_length_nsmul fees _ each
  rw [feesLength,nsmul_eq_mul] at paid
  let input := tested.map Prod.fst
  have len : input.length = rows.length := by simp [input,tested]
  obtain ⟨_,word,fee⟩ := tally_spec input
  rw [len] at word fee
  have decodeFee := (decode_paid (tally input).1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right word 1) 2))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add paid fee) decodeFee) _) _

end DirectedFlowCutGap.MeasuredSupportMultiplicity
