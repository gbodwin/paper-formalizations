import OnlineReachabilityPreservers.PeakBlocks

/-! Slot count, width and exact mass at any offset. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

open scoped Sigma.Lex
variable {W : ℕ} {r : Fin W}

theorem width (rows : Fin p → List (Fin n)) (r : Fin W)
    (nd : ∀ i, (rows i).Nodup) (j : Slot rows r) :
    (pieces rows r j).length ≤ W := by
  have ss : (pieces rows r j).Nodup := List.filter_sublist.nodup (nd j.fst)
  rw [← List.toFinset_card_of_nodup ss]
  apply le_trans _ (card_range W).le
  apply card_le_card_of_injOn (fun z => ((rows j.fst).idxOf z+r.val)%W)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
  intro x hx y hy eq
  obtain ⟨on,_,a⟩ := mem_piece.mp (List.mem_toFinset.mp hx)
  have b := (mem_piece.mp (List.mem_toFinset.mp hy)).2.2
  have first := Nat.mod_add_div ((rows j.fst).idxOf x+r.val) W
  have second := Nat.mod_add_div ((rows j.fst).idxOf y+r.val) W
  change ((rows j.fst).idxOf x+r.val)%W = ((rows j.fst).idxOf y+r.val)%W at eq
  rw [a] at first
  rw [b] at second
  exact (List.idxOf_inj on).mp (by omega)

theorem slots (rows : Fin p → List (Fin n)) (r : Fin W) :
    Fintype.card (Slot rows r)*W ≤ (∑ i, (rows i).length) + 2*p*W := by
  simp only [Slot,ShiftedHalfSixBlockIndex,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin]
  rw [sum_mul]
  have h (i : Fin p) :
      (((rows i).length+r.val)/W+1)*W ≤ (rows i).length+2*W := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self ((rows i).length + r.val) W
    omega
  refine (sum_le_sum (s := univ) fun i _ => h i).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

theorem ledger (nd : ∀ i, (rows i).Nodup) (r : Fin W) :
    (∑ j, (pieces rows r j).length) + (∑ i, (lost rows r i).card) =
      ∑ i, (rows i).length := by
  change (∑ j : (Σ i : Fin p, Fin (((rows i).length+r.val)/W+1)), (pieces rows r j).length) + _ = _
  rw [Fintype.sum_sigma,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let tag (z : Fin n) := ((rows i).idxOf z+r.val)/W
  let cnt := ((rows i).length+r.val)/W+1
  let keep := (rows i).toFinset.filter fun z => ¬ crosses rows r i z
  let piece (q : ℕ) := (rows i).filter fun z => decide (¬ crosses rows r i z ∧ tag z = q)
  have h : keep.card = ∑ q ∈ range cnt, (keep.filter fun z => tag z = q).card := by
    apply card_eq_sum_card_fiberwise
    intro z hz
    have h := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (mem_filter.mp hz).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add_right h.le _)))
  have e (q : ℕ) : (piece q).length = (keep.filter fun z => tag z = q).card := by
    rw [← List.toFinset_card_of_nodup (List.filter_sublist.nodup (nd i))]
    congr 1
    ext z
    simp only [keep,List.mem_toFinset,List.mem_filter,mem_filter,decide_eq_true_eq,and_assoc]
  change (∑ q : Fin cnt, (piece q.val).length) + _ = _
  rw [Fin.sum_univ_eq_sum_range (fun v => (piece v).length),sum_congr rfl (fun q _ => e q),← h,
    add_comm]
  unfold lost keep
  rw [card_filter_add_card_filter_not,List.toFinset_card_of_nodup (nd i)]

end OnlineReachabilityPreservers.PeakCount
