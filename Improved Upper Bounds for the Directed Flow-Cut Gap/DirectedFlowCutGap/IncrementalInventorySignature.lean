import DirectedFlowCutGap.MeasuredInventorySignature

/-! Extend the stored binary count vector by one cut. Each coordinate
observes the new cut once. Unselected coordinates keep their stored word. -/
namespace DirectedFlowCutGap.IncrementalInventorySignature

open scoped BigOperators
open BinaryArithmetic (Bits value addCanonical canonical_values canonical_charges)
open MeasuredInventorySignature (keys keys_spec countBudget)

private def update (selected : Bool) (prior : Bits) : Bits × Nat :=
  if selected then
    let added := addCanonical prior [true]
    (added.1,added.2+1)
  else (prior,1)

private theorem update_fee_le (selected : Bool) {B : Nat} (prior : Bits) (fit : prior.length ≤ B) (positive : 1 ≤ B) :
    (update selected prior).2 ≤ 32*(B+2)+1 := by
  cases selected with
  | false => simp only [update,Bool.false_eq_true,ite_false]; omega
  | true =>
    have bound := (canonical_charges (B := B) (ys := [true]) fit (by simpa using positive)).1
    simp only [update,ite_true]
    omega

def advance {C : Type} {k : Nat} (present : C → Fin k → Bool) (cut : C) (previous : Vector Bits k) :
    Vector Bits k × Nat :=
  let updated := Vector.ofFn fun (i : Fin k) => update (present cut i) previous[i.val]
  (updated.map Prod.fst,(updated.toList.map Prod.snd).sum)

theorem advance_value {C : Type} {k : Nat} (present : C → Fin k → Bool) (cut : C) (previous : List C) :
    (advance present cut (keys present previous).1).1 = (keys present (cut::previous)).1 := by
  apply Vector.ext
  intro i bound
  let hit : Fin k := ⟨i,bound⟩
  simp only [advance,keys,Vector.getElem_map,Vector.getElem_ofFn]
  change (update (present cut hit) (MeasuredInventorySignature.count (fun x => present x hit) previous).1).1 =
    (MeasuredInventorySignature.count (fun x => present x hit) (cut::previous)).1
  cases chosen : present cut hit with
  | false => simp only [update,chosen,Bool.false_eq_true,ite_false,MeasuredInventorySignature.count]
  | true => simp only [update,chosen,ite_true,MeasuredInventorySignature.count]

theorem advance_fee_le {C : Type} {k B : Nat} (present : C → Fin k → Bool) (cut : C)
    (previous : Vector Bits k) (fits : ∀ i : Fin k, previous[i.val].length ≤ B) (positive : 1 ≤ B) :
    (advance present cut previous).2 ≤ k*(32*(B+2)+1) := by
  simp only [advance,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  calc
    _ ≤ ∑ _ : Fin k, (32*(B+2)+1) := Finset.sum_le_sum fun i _ =>
      update_fee_le (present cut i) previous[i.val] (fits i) positive
    _ = _ := by simp

theorem advance_fee_le_of_family {C : Type} {k : Nat} (present : C → Fin k → Bool) (cut : C) (previous : List C) :
    (advance present cut (keys present previous).1).2 ≤ k*(32*((previous.length+1).size+2)+1) := by
  apply advance_fee_le
  · intro i
    exact ((keys_spec present previous).2.1 i).trans (Nat.size_le_size (Nat.le_succ _))
  · exact Nat.succ_le_iff.mpr (Nat.size_pos.mpr (by omega))

end DirectedFlowCutGap.IncrementalInventorySignature
