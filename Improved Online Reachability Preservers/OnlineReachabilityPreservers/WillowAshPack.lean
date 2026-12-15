import OnlineReachabilityPreservers.WillowAshSplit

/-! Pack the positions lying strictly above their scores. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
variable {f : Score n p}

theorem pack (s : Sound rows) (nd : (src i).Nodup) (sub : (rows i).Sublist (src i))
    (pw : 0 < W) (q : Window src rows W f) (far : ∀ x ∈ rows i, f i x < block src W i x) :
    ∃ pieces : Slot src W i → List (Fin n),
      (∀ j, (pieces j).Sublist (rows i)) ∧
      (∀ ⦃j k x⦄, j ≠ k → x ∈ pieces j → x ∈ pieces k → False) ∧
      (∀ j, (pieces j).length ≤ W) ∧
      (rows i).length ≤ 5 * ∑ j, (pieces j).length ∧
      (∀ ⦃j x y⦄, Before pieces j x y → Paired src rows W f i x y) ∧
      (∀ ⦃j k x y z w⦄, j ≠ k → Before pieces j x y → Before pieces k z w →
        Compatible src rows W f i x z w) := by
  have part : (rows i).toFinset ⊆ (src i).toFinset :=
    fun _ h => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h))
  obtain ⟨t,inside,keep,tag,fit,same,cut,mid⟩ :=
    batch (src i) nd pw _ part (f i) (q.cap i) (fun x hx => far x (List.mem_toFinset.mp hx))
  let pieces (j : Slot src W i) := (rows i).filter fun x => decide (x ∈ t ∧ tag x = j)
  have below (j) : (pieces j).Sublist (rows i) := List.filter_sublist
  have mem {x j} : x ∈ pieces j ↔ x ∈ t ∧ tag x = j := by
    simp only [pieces,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (inside h.1),h⟩⟩
  have len (j) : (pieces j).length = (t.filter fun x => tag x = j).card := by
    have eq : (pieces j).toFinset = t.filter fun x => tag x = j := by
      ext x
      rw [List.mem_toFinset,mem,mem_filter]
    rw [← eq,List.toFinset_card_of_nodup ((below j).nodup (s.1 _))]
  refine ⟨pieces,below,?_,fun j => (len j).trans_le (fit j),?_,?_,?_⟩
  · intro a b x ne hx hy
    exact ne ((mem.mp hx).2.symm.trans (mem.mp hy).2)
  · have total : (∑ j, (pieces j).length) = t.card := by
      simp_rw [len]
      exact (card_eq_sum_card_fiberwise (f := tag) (t := univ) (fun _ _ => mem_univ _)).symm
    rw [total]
    rwa [List.toFinset_card_of_nodup (s.1 i)] at keep
  · intro j x y xy
    have h : Before rows i x y := listBefore_of_sublist (paths := fun _ => rows i)
      (cut := pieces) (s.1 i) (below j) xy
    exact ⟨h,same x y ((mem.mp xy.1).2.trans (mem.mp xy.2.1).2.symm),far x h.1⟩
  intro j k x y z w ne xy zw
  obtain ⟨ht,hj⟩ := mem.mp xy.1
  obtain ⟨ut,hk⟩ := mem.mp zw.1
  obtain ⟨vt,vk⟩ := mem.mp zw.2.1
  refine ⟨cut x ht w vt,?_⟩
  intro zx xw eq
  have id := mid z x w (listBefore_of_sublist nd sub zx).2.2
    (listBefore_of_sublist nd sub xw).2.2 eq (hk.trans vk.symm)
  exact ne (hj.symm.trans (id.symm.trans hk))

end OnlineReachabilityPreservers.Ash
