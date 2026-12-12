import OnlineReachabilityPreservers.RavelRank

/-! Pack the positions missed by the compatible-score construction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n p L : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def rest (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) :=
  (rows i).toFinset \ compatibleRowEndpoints rows i L

/-- Empty slots are allowed. All positions in an occupied slot have the
same key, even if several slots have to be used for that key. -/
theorem pack (i : Fin p) (nd : (rows i).Nodup) (pos : 0 < L) :
    ∃ parts : Fin (2*((rows i).length/L)+1) → List (Fin n), ∃ label : Fin (2*((rows i).length/L)+1) → Fin (n+1),
      (∀ j, (parts j).Sublist (rows i)) ∧
      (∀ j, (parts j).length ≤ L) ∧
      (rest rows L i).card ≤ 5 * ∑ j, (parts j).length ∧
      (∀ j x, x ∈ parts j → x ∈ rest rows L i ∧ 0 < early rows i x ∧ label j = key rows L i x) ∧
      ∀ ⦃j k x y⦄, x ∈ parts j → y ∈ parts k →
        (x = y ∨ (rows i).idxOf x/L = early rows i y/L) → j = k := by
  classical
  let s := rest rows L i
  have sub : s ⊆ (rows i).toFinset := sdiff_subset
  have limit (x) : early rows i x ≤ (rows i).length := by
    unfold early rowStartRank
    apply Finset.sup_le
    intro y _
    exact List.idxOf_le_length
  let score (x) : Fin ((rows i).length/L+1) :=
    ⟨early rows i x / L,Nat.lt_succ_of_le (Nat.div_le_div_right (limit x))⟩
  obtain ⟨t,inside,keep,tag,fit,same,forced⟩ := exists_row_score_tags (rows i) nd pos s sub score
  let J := Fin (2*((rows i).length/L)+1)
  let parts (j : J) := (rows i).filter fun x => decide (x ∈ t ∧ tag x = j)
  have below (j) : (parts j).Sublist (rows i) := List.filter_sublist
  have mem {x j} : x ∈ parts j ↔ x ∈ t ∧ tag x = j := by
    simp only [parts,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub (inside h.1)),h⟩⟩
  have len (j : J) : (parts j).length = (t.filter fun x => tag x = j).card := by
    have eq : (parts j).toFinset = t.filter fun x => tag x = j := by
      ext x
      rw [List.mem_toFinset,mem,mem_filter]
    rw [← eq,List.toFinset_card_of_nodup ((below j).nodup nd)]
  have const (j) : ∃ k, ∀ x ∈ parts j, k = key rows L i x := by
    by_cases e : ∃ x, x ∈ parts j
    · obtain ⟨x,hx⟩ := e
      refine ⟨key rows L i x,fun y hy => ?_⟩
      obtain ⟨a,u⟩ := mem.mp hx
      obtain ⟨b,v⟩ := mem.mp hy
      apply Fin.ext
      rw [key_val nd ((below j).subset hx),key_val nd ((below j).subset hy)]
      exact congrArg Fin.val (same x a y b (u.trans v.symm))
    exact ⟨0,fun x hx => (e ⟨x,hx⟩).elim⟩
  choose label value using const
  refine ⟨parts,label,below,fun j => (len j).trans_le (fit j),?_,?_,?_⟩
  · have total : (∑ j, (parts j).length) = t.card := by
      simp_rw [len]
      exact (card_eq_sum_card_fiberwise (f := tag) (t := univ) (fun _ _ => mem_univ _)).symm
    rw [total]
    exact keep
  · intro j x hx
    have a := inside (mem.mp hx).1
    refine ⟨a,Nat.pos_of_ne_zero fun e => ?_,value j x hx⟩
    exact (mem_sdiff.mp a).2 (mem_filter.mpr ⟨sub a,.inr (.inl e)⟩)
  intro j k x y hx hy eq
  obtain ⟨a,u⟩ := mem.mp hx
  obtain ⟨b,v⟩ := mem.mp hy
  exact u.symm.trans ((eq.elim (congrArg tag) (forced x a y b)).trans v)

end OnlineReachabilityPreservers.Ravel
