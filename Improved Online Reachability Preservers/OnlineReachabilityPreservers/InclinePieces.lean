import OnlineReachabilityPreservers.InclineNear

/-! Turn the chosen keys into disjoint short ordered sublists. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {u : Fin p → List (Fin n)} {i : Fin p} {S : Finset (Fin n)}

abbrev Slots (u : Fin p → List (Fin n)) (i : Fin p) (L : ℕ) := Fin (2*((u i).length/L)+1)

def Packed (u : Fin p → List (Fin n)) (i : Fin p) (L : ℕ)
    (parts : Slots u i L → List (Fin n)) : Prop :=
  (∀ j, (parts j).Sublist (u i)) ∧
  (∀ ⦃j k x⦄, j ≠ k → x ∈ parts j → x ∈ parts k → False) ∧
  (∀ j, (parts j).length ≤ L) ∧
  Clear u parts (fun _ => i) (fun j _ w => arcRank u j w) (fun j z _ => arcRank u j z) ∧
  Clear u parts (fun _ => i) (fun j z _ => riverRank u j z) (fun j _ w => riverRank u j w)

theorem pieces (nd : (u i).Nodup) (pos : 0 < L) (sub : S ⊆ mixed u i L)
    (skip : ∀ x ∈ mixed u i L, loc u i L x ≠ a u i L x)
    (good : Independent (fall u i L) S ∨ Independent (rise u i L) S) :
    ∃ parts, Packed u i L parts ∧ S.card^2 ≤ 625*((u i).length+L)*∑ j, (parts j).length := by
  obtain ⟨T,small,key,gain,ok⟩ := chooseKey nd pos sub skip good
  have on : T ⊆ (u i).toFinset := small.trans (sub.trans sdiff_subset)
  obtain ⟨t,inside,pay,tag,fit,same,forced⟩ := exists_row_score_tags (u i) nd pos T on key
  let J := Slots u i L
  let parts (j : J) := (u i).filter fun x => decide (x ∈ t ∧ tag x = j)
  have below (j) : (parts j).Sublist (u i) := List.filter_sublist
  have mem {x j} : x ∈ parts j ↔ x ∈ t ∧ tag x = j := by
    simp only [parts,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (on (inside h.1)),h⟩⟩
  have len (j : J) : (parts j).length = (t.filter fun x => tag x = j).card := by
    have eq : (parts j).toFinset = t.filter fun x => tag x = j := by
      ext x
      rw [List.mem_toFinset,mem,mem_filter]
    rw [← eq,List.toFinset_card_of_nodup ((below j).nodup nd)]
  have lift {j x y} (h : Before parts j x y) : (u i).idxOf x < (u i).idxOf y :=
    (listBefore_of_sublist (paths := fun _ : J => u i) nd (below j) h).2.2
  have guard {j k : J} {x z w : Fin n} (apart : j ≠ k) (mx : x ∈ parts j)
      (zw : Before parts k z w)
      (h : a u i L w ≤ loc u i L x ∧ loc u i L x ≤ a u i L z ∨
        b u i L z ≤ loc u i L x ∧ loc u i L x ≤ b u i L w) : False := by
    obtain ⟨xt,xj⟩ := mem.mp mx
    obtain ⟨zt,zk⟩ := mem.mp zw.1
    obtain ⟨wt,wk⟩ := mem.mp zw.2.1
    have eq := ok z (inside zt) w (inside wt) (lift zw)
      (same z zt w wt (zk.trans wk.symm)) x (inside xt) h
    exact apart (xj.symm.trans ((forced x xt z zt (congrArg Fin.val eq)).trans zk))
  refine ⟨parts,⟨below,?_,fun j => (len j).trans_le (fit j),?_,?_⟩,?_⟩
  · intro j k x ne hx hy
    exact ne ((mem.mp hx).2.symm.trans (mem.mp hy).2)
  · intro j k x y z w ne _ xy zw lo hi
    exact guard ne xy.1 zw (.inl ⟨Nat.div_le_div_right lo,Nat.div_le_div_right ((lift xy).le.trans hi)⟩)
  · intro j k x y z w ne _ xy zw lo hi
    exact guard ne xy.1 zw (.inr ⟨Nat.div_le_div_right lo,Nat.div_le_div_right ((lift xy).le.trans hi)⟩)
  have total : (∑ j, (parts j).length) = t.card := by
    simp_rw [len]
    exact (card_eq_sum_card_fiberwise (f := tag) (t := univ) (fun _ _ => mem_univ _)).symm
  rw [total]
  exact gain.trans ((Nat.mul_le_mul_left _ pay).trans_eq (by ring))

end OnlineReachabilityPreservers.Incline
