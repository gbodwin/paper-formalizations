import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.BinaryDivision
import DirectedFlowCutGap.BinaryFractionalWalkOracle
import Batteries.Data.Vector.Lemmas

/-! Binary checks of the summed positive increments on the original arcs. -/
namespace DirectedFlowCutGap.MeasuredAlignedQuotaCheck

open scoped BigOperators
open BinaryArithmetic (Bits value value_lt lessEqual lessEqual_spec addCanonical canonical_values canonical_charges)
open BinaryNaturalView (encode encode_bits encode_value encode_paid)
open BinaryFractionalWalkOracle (Adjacency)

private def increment (before after : Nat) : Bits × Nat :=
  let left := encode before
  let right := encode after
  let difference := BinaryDivision.sub right.1 left.1
  (difference.1,left.2+right.2+difference.2+4)

private theorem increment_value (before after : Nat) : value (increment before after).1 = after-before := by
  simp only [increment,(BinaryDivision.sub_spec _ _).1,encode_value]

private def incrementBudget (width : Nat) : Nat :=
  32*(width+1)^2+64*(width+width+1)+4

private theorem increment_paid {before after width : Nat}
    (left : before.size ≤ width) (right : after.size ≤ width) :
    (increment before after).1.length ≤ width ∧ (increment before after).2 ≤ incrementBudget width := by
  obtain ⟨_,size,fee⟩ := BinaryDivision.sub_spec (encode after).1 (encode before).1
  rw [encode_value,encode_value] at size
  have bitsBefore : (encode before).1.length ≤ width := by rwa [encode_bits,Nat.size_eq_bits_len]
  have bitsAfter : (encode after).1.length ≤ width := by rwa [encode_bits,Nat.size_eq_bits_len]
  have diffFit := (Nat.size_le_size (Nat.sub_le after before)).trans right
  have paidBefore : (encode before).2 ≤ 16*(width+1)^2 := (encode_paid before).trans (by gcongr)
  have paidAfter : (encode after).2 ≤ 16*(width+1)^2 := (encode_paid after).trans (by gcongr)
  have subPaid := fee.trans (Nat.mul_le_mul_left _ (by omega : (encode after).1.length+
    (encode before).1.length+1 ≤ width+width+1))
  refine ⟨size.trans_le diffFit,?_⟩
  simp only [increment,incrementBudget]
  omega

private def sumIncrements {α : Type} (before after : α → Nat) : List α → Bits × Nat
  | [] => ([],1)
  | j :: rest =>
    let head := increment (before j) (after j)
    let tail := sumIncrements before after rest
    let total := addCanonical head.1 tail.1
    (total.1,head.2+tail.2+total.2+4)

private theorem sumIncrements_value {α : Type} (before after : α → Nat) (items : List α) :
    value (sumIncrements before after items).1 = (items.map fun j => after j-before j).sum := by
  induction items with
  | nil => rfl
  | cons j rest ih =>
    simp only [sumIncrements,(canonical_values _ _).1,increment_value,ih,List.map_cons,List.sum_cons]

private def stepBudget (width count : Nat) : Nat := incrementBudget width+32*(width+count+2)+4

private theorem sumIncrements_paid {α : Type} (before after : α → Nat) (items : List α) {width : Nat}
    (fit : ∀ j ∈ items, (before j).size ≤ width ∧ (after j).size ≤ width) :
    (sumIncrements before after items).1.length ≤ width+items.length ∧
      (sumIncrements before after items).2 ≤ items.length*stepBudget width items.length+1 := by
  induction items with
  | nil => simp [sumIncrements]
  | cons j rest ih =>
    let head := increment (before j) (after j)
    let tail := sumIncrements before after rest
    have atHead := fit j List.mem_cons_self
    have hp := increment_paid atHead.1 atHead.2
    have tp := ih (fun item listed => fit item (List.mem_cons_of_mem _ listed))
    let widthNow := width+rest.length
    have hWidth : head.1.length ≤ widthNow := hp.1.trans (Nat.le_add_right _ _)
    have tWidth : tail.1.length ≤ widthNow := tp.1
    have sumWidth : (addCanonical head.1 tail.1).1.length ≤ widthNow+1 := by
      rw [(canonical_values _ _).2.2.1,Nat.size_le,Nat.pow_succ]
      have h := (value_lt head.1).trans_le (Nat.pow_le_pow_right (by decide) hWidth)
      have t := (value_lt tail.1).trans_le (Nat.pow_le_pow_right (by decide) tWidth)
      omega
    have addWork := (canonical_charges hWidth tWidth).1
    have tailWork : tail.2 ≤ rest.length*stepBudget width (rest.length+1)+1 :=
      tp.2.trans (by unfold stepBudget; gcongr; omega)
    have headWork : head.2 + (addCanonical head.1 tail.1).2+4 ≤ stepBudget width (rest.length+1) := by
      have paid : head.2 ≤ incrementBudget width := hp.2
      unfold stepBudget
      dsimp only [widthNow] at addWork
      omega
    refine ⟨sumWidth,?_⟩
    change head.2+tail.2+(addCanonical head.1 tail.1).2+4 ≤ _
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def checkArc {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat)
    (quota : Fin n × Fin n → Nat) (u v : Fin n) : Bool × Nat :=
  if A[u.val][v.val] then
    let total := sumIncrements (fun j => P j u) (fun j => P j v) (List.finRange k)
    let cap := encode (quota (u,v))
    let checked := lessEqual total.1 cap.1
    (checked.1,total.2+cap.2+checked.2+6)
  else (true,4)

private theorem checkArc_value {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat)
    (quota : Fin n × Fin n → Nat) (u v : Fin n) :
    (checkArc A P quota u v).1 = true ↔
      (A[u.val][v.val] = true → (∑ j : Fin k, (P j v-P j u)) ≤ quota (u,v)) := by
  by_cases edge : A[u.val][v.val] = true
  · simp only [checkArc,edge,ite_true,true_implies,(lessEqual_spec _ _).1,sumIncrements_value,encode_value]
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  · simp [checkArc,edge]

private def arcBudget (k width : Nat) : Nat :=
  k*stepBudget width k+1+16*(width+1)^2+17*(width+k+1)+6

private theorem checkArc_paid {n k width : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat)
    (quota : Fin n × Fin n → Nat) (u v : Fin n) (fit : ∀ j w, (P j w).size ≤ width)
    (quotaFit : (quota (u,v)).size ≤ width) : (checkArc A P quota u v).2 ≤ arcBudget k width := by
  by_cases edge : A[u.val][v.val] = true
  · let total := sumIncrements (fun j => P j u) (fun j => P j v) (List.finRange k)
    let cap := encode (quota (u,v))
    have bound := sumIncrements_paid (fun j => P j u) (fun j => P j v) (List.finRange k)
      (fun j _ => ⟨fit j u,fit j v⟩)
    have length : total.1.length ≤ width+k := by simpa only [total,List.length_finRange] using bound.1
    have sumWork : total.2 ≤ k*stepBudget width k+1 := by
      simpa only [total,List.length_finRange] using bound.2
    have capWidth : cap.1.length ≤ width+k := by
      dsimp only [cap]
      rw [encode_bits,Nat.size_eq_bits_len]
      omega
    have capWork : cap.2 ≤ 16*(width+1)^2 :=
      (encode_paid _).trans (by gcongr)
    have compare := (lessEqual_spec total.1 cap.1).2.trans
      (Nat.mul_le_mul_left 17 (Nat.add_le_add_right (max_le length capWidth) 1))
    rw [checkArc,ite_eq_left edge]
    change total.2+cap.2+(lessEqual total.1 cap.1).2+6 ≤ arcBudget k width
    unfold arcBudget
    omega
  · simp [checkArc,edge,arcBudget]

def check {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat) (quota : Fin n × Fin n → Nat) : Bool × Nat :=
  let results := Vector.ofFn fun u : Fin n => Vector.ofFn fun v : Fin n => checkArc A P quota u v
  ((List.finRange n).all (fun u => (List.finRange n).all (fun v => ((results.get u).get v).1)),
    (∑ u : Fin n, ∑ v : Fin n, ((results.get u).get v).2) + 8*n*n+n+2)

theorem check_value {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat) (quota : Fin n × Fin n → Nat) :
    (check A P quota).1 = true ↔
      ∀ e : Fin n × Fin n, A[e.1.val][e.2.val] = true → (∑ j : Fin k, (P j e.2-P j e.1)) ≤ quota e := by
  simp only [check,Vector.get_ofFn,List.all_eq_true,List.mem_finRange,true_implies,checkArc_value]
  exact ⟨fun h e => h e.1 e.2, fun h u v => h (u,v)⟩

def budget (n k width : Nat) : Nat := n*n*arcBudget k width + 8*n*n+n+2

theorem budget_mono {n m k l width limit : Nat}
    (dimensions : n ≤ m) (groups : k ≤ l) (fits : width ≤ limit) :
    budget n k width ≤ budget m l limit := by
  unfold budget arcBudget stepBudget incrementBudget
  gcongr

theorem check_paid {n k width : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat)
    (quota : Fin n × Fin n → Nat) (fits : ∀ j v, (P j v).size ≤ width) (quotaFit : ∀ e, (quota e).size ≤ width) :
    (check A P quota).2 ≤ budget n k width := by
  have bounded : (∑ u : Fin n, ∑ v : Fin n, (checkArc A P quota u v).2) ≤ n*n*arcBudget k width := by
    calc
      _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, arcBudget k width :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => checkArc_paid A P quota u v fits (quotaFit (u,v))
      _ = _ := by simp [Nat.mul_assoc]
  simp only [check,Vector.get_ofFn,budget]
  omega

end DirectedFlowCutGap.MeasuredAlignedQuotaCheck
