import OnlineReachabilityPreservers.WillowCorners

/-! A row with no fork can be cut using a single pivot type. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

abbrev Slot (src : Family n p) (W : ℕ) (i : Fin p) :=
  Fin (2*((src i).length/W)+1)

theorem pack (s : Sound rows) (nd : (src i).Nodup) (sub : (rows i).Sublist (src i))
    (pw : 0 < W) (none : ∀ z ∈ rows i, ¬ Fork src rows W i z) :
    ∃ pieces : Slot src W i → List (Fin n),
      (∀ j, (pieces j).Sublist (rows i)) ∧
      (∀ ⦃j k x⦄, j ≠ k → x ∈ pieces j → x ∈ pieces k → False) ∧
      (∀ j, (pieces j).length ≤ W) ∧
      (rows i).length ≤ 20 * ∑ j, (pieces j).length ∧
      Separated rows pieces (fun _ => i) := by
  let D (k) := (rows i).toFinset.filter fun z => Kind src rows W i z k
  obtain ⟨k,_,top⟩ := exists_max_image univ (fun k => (D k).card) univ_nonempty
  have cover : (rows i).toFinset ⊆ univ.biUnion D := by
    intro z hz
    obtain ⟨r,h⟩ := classify (none z (List.mem_toFinset.mp hz))
    exact mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨hz,h⟩⟩
  have share : (rows i).length ≤ 4*(D k).card := by
    rw [← List.toFinset_card_of_nodup (s.1 i)]
    exact (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum top).trans_eq
      (by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul])))
  let rank (z) : Fin ((src i).length / W + 1) :=
    ⟨pivot src rows W i z k,Nat.lt_succ_of_le (pivot_le ..)⟩
  have incl : D k ⊆ (src i).toFinset :=
    fun _ h => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp (mem_filter.mp h).1))
  obtain ⟨t,inside,keep,tag,fit,same,forced⟩ :=
    exists_row_score_tags (src i) nd pw (D k) incl rank
  let pieces (j : Slot src W i) := (rows i).filter fun x => decide (x ∈ t ∧ tag x = j)
  have below (j) : (pieces j).Sublist (rows i) := List.filter_sublist
  have mem {x j} : x ∈ pieces j ↔ x ∈ t ∧ tag x = j := by
    simp only [pieces,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (mem_filter.mp (inside h.1)).1,h⟩⟩
  have len (j) : (pieces j).length = (t.filter fun x => tag x = j).card := by
    have eq : (pieces j).toFinset = t.filter fun x => tag x = j := by
      ext x
      rw [List.mem_toFinset,mem,mem_filter]
    rw [← eq,List.toFinset_card_of_nodup ((below j).nodup (s.1 _))]
  refine ⟨pieces,below,?_,fun j => (len j).trans_le (fit j),?_,?_⟩
  · intro a b x ne hx hy
    exact ne ((mem.mp hx).2.symm.trans (mem.mp hy).2)
  · have total : (∑ j, (pieces j).length) = t.card := by
      simp_rw [len]
      exact (card_eq_sum_card_fiberwise (f := tag) (t := univ) (fun _ _ => mem_univ _)).symm
    rw [total]
    omega
  intro j l x y z w ne _ xy zw b link start
  have pair : (if b then w else z) ∈ pieces l ∧ (if b then z else w) ∈ pieces l := by
    cases b
    · exact ⟨zw.1,zw.2.1⟩
    exact ⟨zw.2.1,zw.1⟩
  obtain ⟨ht,hl⟩ := mem.mp pair.1
  obtain ⟨ut,ul⟩ := mem.mp pair.2
  obtain ⟨lo,hi⟩ := bracket s nd sub (mem_filter.mp (inside ut)).2
    (mem_filter.mp (inside ht)).2 start link
  have eq := congrArg Fin.val (same _ ut _ ht (ul.trans hl.symm))
  have ord : block src W i x ≤ block src W i y :=
    Nat.div_le_div_right (listBefore_of_sublist (paths := fun _ : Slot src W i => src i) (cut := pieces) nd ((below j).trans sub) xy).2.2.le
  obtain ⟨xt,xj⟩ := mem.mp xy.1
  exact ne (xj.symm.trans ((forced _ xt _ ht
    (le_antisymm ((ord.trans lo).trans_eq eq) hi)).trans hl))

end OnlineReachabilityPreservers.Willow
